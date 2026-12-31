import PvsNP.AffinePropagation

/-! End-to-end certified preprocessing and counting after affine
union inference. The remaining non-affine clauses are handled by
the existing exact frontier, not by a completeness assumption. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_congr)

theorem pull_none {n : Nat} {s : Space} {es : Events}
    (e : pull n s es=none) : ∀ t∈es,merge n s t=none := by
  induction es with
  | nil => simp
  | cons t ts ih =>
    unfold pull at e
    cases d : merge n s t with
    | some u => simp [d] at e
    | none =>
      rw [d] at e
      have r : pull n s ts=none := by
        cases z : pull n s ts <;> simp_all
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact d
      · exact ih r x hx

theorem once_none {n : Nat} {es : Events} (e : once n es=none) :
    es.Pairwise (fun s t => merge n s t=none) := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons s es ih =>
    unfold once at e
    cases d : pull n s es with
    | some z =>
      obtain ⟨u,rest⟩ := z
      simp [d] at e
    | none =>
      rw [d] at e
      have r : once n es=none := by cases z : once n es <;> simp_all
      exact List.pairwise_cons.mpr ⟨pull_none d,ih r⟩

theorem no_merge {n : Nat} {s t : Space} (h : merge n s t=none) :
    subsetSpace s t=false ∧ subsetSpace t s=false ∧ join n s t=none := by
  unfold merge at h
  split at h
  · contradiction
  next a =>
    split at h
    · contradiction
    next b => exact ⟨Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr b,h⟩

theorem reduced_antichain {n : Nat} {p : Problem} (h : Reduced n p) :
    p.2.Pairwise (fun s t =>
      subsetSpace s t=false ∧ subsetSpace t s=false ∧ join n s t=none) :=
  (once_none h.1).imp fun e => no_merge e

def Contained (n : Nat) (p : Problem) : Prop :=
  ∀ s∈p.2,Included n s p.1

theorem contained_iff {n : Nat} {p : Problem} :
    Contained n p ↔ ∀ a : Bits,a.length=n → hit p.2 a=true → systemTest p.1.basis a=true := by
  constructor
  · intro h a len yes
    obtain ⟨s,hs,hm⟩ := List.any_eq_true.mp yes
    exact (system_test_exact _ _).mpr (h s hs a len ((system_test_exact _ _).mp hm))
  · intro h s hs a len m
    exact (system_test_exact _ _).mp (h a len (List.any_eq_true.mpr ⟨s,hs,(system_test_exact _ _).mpr m⟩))

theorem restrict_contained {n : Nat} {p : Space} {es : Events}
    (hp : p.Valid n) (he : Valid n es) : Contained n (p,restrict n p es) := by
  apply contained_iff.mpr
  intro a len yes
  rw [restrict_exact hp he len] at yes
  exact (Bool.and_eq_true_iff.mp yes).1

theorem compress_contained {n : Nat} {p : Problem}
    (hp : p.Valid n) (hc : Contained n p) : Contained n (p.1,compress n p.2) := by
  apply contained_iff.mpr
  intro a len yes
  exact contained_iff.mp hc a len ((compress_info hp.2).2.2.2 a len ▸ yes)

theorem selected_contained {n : Nat} {p : Problem}
    (hp : p.Valid n) (hc : Contained n p) : Contained n (p.1,selected n p.1 p.2) := by
  apply contained_iff.mpr
  intro a len yes
  exact contained_iff.mp hc a len ((selected_info p.1 hp.2).2.2 a len ▸ yes)

theorem propagate_contained {n fuel : Nat} {p q : Problem}
    (hp : p.Valid n) (hc : Contained n p) (e : propagate n fuel p=some q) :
    Contained n q := by
  induction fuel generalizing p q with
  | zero => cases e; exact hc
  | succ fuel ih =>
    obtain ⟨p,es⟩ := p
    have hv := (selected_info p hp.2).1
    rw [propagate] at e
    split at e
    · contradiction
    · cases ec : candidate n p (selected n p es) with
      | none =>
        rw [ec] at e
        cases e
        exact selected_contained hp hc
      | some t =>
        rw [ec] at e
        obtain ⟨s,hs,d⟩ := candidate_exists ec
        have ht := difference_valid hp.1 (hv s hs) d
        exact ih ⟨ht,restrict_valid ht hv⟩ (restrict_contained ht hv) e

/-- A reduced nonempty base contains no forbidden event of codimension
zero or one. No forced affine half remains among the compressed events. -/
theorem reduced_codim {n : Nat} {p : Problem} (hp : p.Valid n)
    (hc : Contained n p) (hr : Reduced n p) {s : Space} (hs : s∈p.2) :
    s.key.free+2≤p.1.key.free := by
  have le := dimension_le (hp.2 s hs) hp.1 (hc s hs)
  have ne : s.key≠p.1.key := by
    intro e
    have yes : p.2.any (fun s => s.key==p.1.key)=true :=
      List.any_eq_true.mpr ⟨s,hs,beq_iff_eq.mpr e⟩
    rw [hr.2.1] at yes
    contradiction
  have lt : s.key.free<p.1.key.free := by
    apply Nat.lt_of_le_of_ne le
    intro d
    exact ne (dimension_equal_key (hp.2 s hs) hp.1 (hc s hs) d)
  apply Classical.byContradiction
  intro h
  have dim : p.1.key.free=s.key.free+1 := by omega
  obtain ⟨t,d⟩ := difference_complete hp.1 (hp.2 s hs) (hc s hs) dim
  rw [candidate_none hr.2.2 s hs] at d
  contradiction

def eventClause (s : Space) : List FormLiteral :=
  s.basis.map fun r => ((r.1,false),!r.2)

theorem false_event_rows (s : Space) : falseRows (eventClause s)=s.basis := by
  unfold falseRows eventClause
  rw [List.map_map]
  induction s.basis with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨cs,b⟩ := r
    cases b <;> simp [falseRow,Function.comp_def]

def clauses (es : Events) : FormCNF := es.map eventClause

theorem clauses_bounded {n : Nat} {es : Events} (he : Valid n es) :
    FormBounded n (clauses es) := by
  intro c hc l hl
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
  exact (he s hs).1 r hr

theorem clauses_exact (es : Events) (a : Bits) :
    testForms (clauses es) a= !hit es a := by
  induction es with
  | nil => rfl
  | cons s es ih =>
    have e := false_rows_exact (eventClause s) a
    rw [false_event_rows] at e
    change (formClauseTest (eventClause s) a && testForms (clauses es) a)=
      !(systemTest s.basis a || hit es a)
    rw [ih,e]
    cases formClauseTest (eventClause s) a <;> cases hit es a <;> decide

def events (n : Nat) (f : FormCNF) : Events := (maximalEvents n f).map Event.space

theorem events_valid {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    Valid n (events n f) := by
  intro s hs
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
  exact (maximal_events_valid hf e he).1

theorem hit_map (es : List Event) (a : Bits) :
    hit (es.map Event.space) a=blocked es a := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (systemTest e.space.basis a || hit (es.map Event.space) a)=
      (systemTest e.space.basis a || blocked es a)
    rw [ih]

theorem events_exact {n : Nat} {f : FormCNF} {a : Bits}
    (hf : FormBounded n f) (len : a.length=n) :
    hit (events n f) a= !testForms f a := by
  rw [events,hit_map,maximal_events_exact hf len]

def prepare (n : Nat) (rs : System) (f : FormCNF) : Option Problem :=
  match normalizeSpace n rs with
  | none => none
  | some p => propagate n (n+1) (p,restrict n p (events n f))

theorem prepare_info {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    ResultValid n (prepare n rs f) ∧
    (∀ p,prepare n rs f=some p → Contained n p ∧ Reduced n p) ∧
    ∀ a : Bits,a.length=n → result (prepare n rs f) a=(systemTest rs a && testForms f a) := by
  unfold prepare
  have he := events_valid hf
  cases e : normalizeSpace n rs with
  | none =>
    refine ⟨fun _ h => by contradiction,fun _ h => by contradiction,?_⟩
    intro a len
    have no : systemTest rs a=false := Bool.eq_false_iff.mpr
      (fun h => normalize_space_none hr e a len ((system_test_exact _ _).mp h))
    simp [result,no]
  | some p =>
    obtain ⟨hp,eq,dim⟩ := normalize_space_valid hr e
    have hv := restrict_valid hp he
    have hpr : Problem.Valid n (p,restrict n p (events n f)) := ⟨hp,hv⟩
    obtain ⟨v,exact⟩ := propagate_info (n+1) hpr
    refine ⟨v,?_,?_⟩
    · intro q hq
      exact ⟨propagate_contained hpr (restrict_contained hp he) hq,
        propagate_reduced hpr (by change p.key.free<n+1; omega) hq⟩
    · intro a len
      have same : systemTest p.basis a=systemTest rs a :=
        Bool.eq_iff_iff.mpr (by simp only [system_test_exact]; exact eq a len)
      rw [exact a len]
      unfold allowed
      rw [restrict_exact hp he len,events_exact hf len,same]
      cases systemTest rs a <;> cases testForms f a <;> decide

def inferredCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  match prepare n rs f with
  | none => 0
  | some p => fusedOrderedCount n p.1.basis (clauses p.2)

theorem inferred_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    inferredCount n rs f=Int.ofNat (countForms n rs f) := by
  obtain ⟨hv,_,hex⟩ := prepare_info hr hf
  unfold inferredCount
  cases e : prepare n rs f with
  | none =>
    rw [count_forms_exact hr hf]
    have z : accepted n rs f=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hw,ok⟩ := List.mem_filter.mp ha
      have h := hex a (ParityProjection.word_length hw)
      rw [e] at h
      change false=(systemTest rs a && testForms f a) at h
      rw [ok] at h
      contradiction
    simp [z]
  | some p =>
    have hp := hv p e
    change fusedOrderedCount n p.1.basis (clauses p.2)=Int.ofNat (countForms n rs f)
    rw [fused_ordered_exact hp.1.1 (clauses_bounded hp.2),
      count_forms_exact hp.1.1 (clauses_bounded hp.2),count_forms_exact hr hf]
    congr 2
    apply List.filter_congr
    intro a ha
    have h := hex a (ParityProjection.word_length ha)
    rw [e] at h
    change allowed p a=(systemTest rs a && testForms f a) at h
    rw [clauses_exact]
    exact h

end PvsNP.CNF.Affine.Union
