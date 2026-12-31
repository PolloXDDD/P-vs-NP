import PvsNP.AffineFrontierDecision

/-! False-clause spaces form a union of forbidden assignments.
Keep only inclusion-maximal affine spaces in that union. Exact
canonical equality and affine entailment remove duplicate and
dominated events before signed contraction. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

def subsetSpace (s t : Space) : Bool :=
  if s.key=t.key then true else t.basis.all (impliedRow s)

theorem subset_space_exact {n : Nat} {s t : Space}
    (hs : s.Valid n) (ht : t.Valid n) :
    subsetSpace s t=true ↔ ∀ a : Bits,a.length=n → Model s.basis a → Model t.basis a := by
  unfold subsetSpace
  split
  next same => exact ⟨fun _ a len m => (valid_same hs ht same a len).mp m,fun _ => rfl⟩
  next no =>
    simp only [List.all_eq_true]
    constructor
    · intro h a len m r hr
      exact (implied_row_iff hs).mp (h r hr) a len m
    · intro h r hr
      exact (implied_row_iff hs).mpr (fun a len m => h a len m r hr)

theorem subset_test {n : Nat} {s t : Space} {a : Bits}
    (hs : s.Valid n) (ht : t.Valid n) (h : subsetSpace s t=true)
    (len : a.length=n) (m : systemTest s.basis a=true) :
    systemTest t.basis a=true :=
  (system_test_exact _ _).mpr ((subset_space_exact hs ht).mp h a len ((system_test_exact _ _).mp m))

structure Event where
  space : Space
  clause : List FormLiteral
  deriving Repr

def Event.Valid (n : Nat) (e : Event) : Prop :=
  e.space.Valid n ∧ (∀ l∈e.clause,l.1.1.length≤n) ∧
    Equiv n e.space.basis (falseRows e.clause)

def makeEvent (n : Nat) (c : List FormLiteral) : Option Event :=
  (normalizeSpace n (falseRows c)).map fun s => ⟨s,c⟩

theorem make_event_valid {n : Nat} {c : List FormLiteral} {t : Event}
    (h : ∀ l∈c,l.1.1.length≤n) (e : makeEvent n c=some t) : t.Valid n := by
  unfold makeEvent at e
  cases es : normalizeSpace n (falseRows c) with
  | none => simp [es] at e
  | some s =>
    simp only [es,Option.map_some,Option.some.injEq] at e
    subst t
    have q := normalize_space_valid (false_rows_bounded h) es
    exact ⟨q.1,h,q.2.1⟩

theorem make_event_clause {n : Nat} {c : List FormLiteral} {t : Event}
    (h : makeEvent n c=some t) : t.clause=c := by
  unfold makeEvent at h
  cases e : normalizeSpace n (falseRows c)
  · simp [e] at h
  · simp only [e,Option.map_some,Option.some.injEq] at h
    subst t
    rfl

theorem make_event_none {n : Nat} {c : List FormLiteral} {a : Bits}
    (h : ∀ l∈c,l.1.1.length≤n) (len : a.length=n)
    (e : makeEvent n c=none) : formClauseTest c a=true := by
  unfold makeEvent at e
  cases es : normalizeSpace n (falseRows c)
  · have no : systemTest (falseRows c) a=false := by
      apply Bool.eq_false_iff.mpr
      intro m
      exact normalize_space_none (false_rows_bounded h) es a len ((system_test_exact _ _).mp m)
    rw [false_rows_exact] at no
    cases e : formClauseTest c a <;> simp_all
  · simp [es] at e

def Event.blocked (t : Event) (a : Bits) : Bool := systemTest t.space.basis a
def blocked (es : List Event) (a : Bits) : Bool := es.any fun t => t.blocked a

theorem event_blocked_exact {n : Nat} {e : Event} {a : Bits}
    (h : e.Valid n) (len : a.length=n) :
    e.blocked a= !formClauseTest e.clause a := by
  rw [←false_rows_exact]
  apply Bool.eq_iff_iff.mpr
  simp only [Event.blocked,system_test_exact]
  exact h.2.2 a len

def EventListValid (n : Nat) (es : List Event) : Prop := ∀ e∈es,e.Valid n

def insertEvent (e : Event) (es : List Event) : List Event :=
  if es.any (fun t => subsetSpace e.space t.space) then es
  else e::es.filter (fun t => !subsetSpace t.space e.space)

theorem insert_event_valid {n : Nat} {e : Event} {es : List Event}
    (he : e.Valid n) (h : EventListValid n es) :
    EventListValid n (insertEvent e es) := by
  unfold insertEvent
  split
  · exact h
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact he
    · exact h t (List.mem_filter.mp hm).1

theorem insert_event_blocked {n : Nat} {e : Event} {es : List Event} {a : Bits}
    (he : e.Valid n) (h : EventListValid n es) (len : a.length=n) :
    blocked (insertEvent e es) a=(e.blocked a || blocked es a) := by
  unfold insertEvent
  split
  next yes =>
    obtain ⟨t,ht,sub⟩ := List.any_eq_true.mp yes
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true]
    constructor
    · exact Or.inr
    · rintro (m | m)
      · exact List.any_eq_true.mpr ⟨t,ht,subset_test he.1 (h t ht).1 sub len m⟩
      · exact m
  next no =>
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true]
    constructor
    · intro m
      obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp m
      rcases List.mem_cons.mp ht with rfl | hm
      · exact .inl yes
      · exact .inr (List.any_eq_true.mpr ⟨t,(List.mem_filter.mp hm).1,yes⟩)
    · rintro (m | m)
      · exact List.any_eq_true.mpr ⟨e,by simp,m⟩
      · obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp m
        cases sub : subsetSpace t.space e.space
        · exact List.any_eq_true.mpr ⟨t,by simp [ht,sub],yes⟩
        · exact List.any_eq_true.mpr ⟨e,by simp,subset_test (h t ht).1 he.1 sub len yes⟩

def maximalEvents (n : Nat) : FormCNF → List Event
  | [] => []
  | c::f =>
    let es := maximalEvents n f
    match makeEvent n c with
    | none => es
    | some e => insertEvent e es

theorem maximal_events_valid {n : Nat} {f : FormCNF} (h : FormBounded n f) :
    EventListValid n (maximalEvents n f) := by
  induction f with
  | nil => intro t ht; contradiction
  | cons c f ih =>
    have tail : EventListValid n (maximalEvents n f) :=
      ih (fun d hd l hl => h d (by simp [hd]) l hl)
    unfold maximalEvents
    cases e : makeEvent n c
    · exact tail
    · exact insert_event_valid (make_event_valid (fun l hl => h c (by simp) l hl) e) tail

theorem maximal_events_exact {n : Nat} {f : FormCNF} {a : Bits}
    (h : FormBounded n f) (len : a.length=n) :
    blocked (maximalEvents n f) a= !testForms f a := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    have ht : FormBounded n f := fun d hd l hl => h d (by simp [hd]) l hl
    have hc : ∀ l∈c,l.1.1.length≤n := fun l hl => h c (by simp) l hl
    unfold maximalEvents
    cases e : makeEvent n c
    · change blocked (maximalEvents n f) a= !(formClauseTest c a && testForms f a)
      rw [make_event_none hc len e,ih ht]
      rfl
    · next t =>
      have valid := make_event_valid hc e
      rw [insert_event_blocked valid (maximal_events_valid ht) len,
        event_blocked_exact valid len,make_event_clause e,ih ht]
      change (!formClauseTest c a || !testForms f a)= !(formClauseTest c a && testForms f a)
      cases formClauseTest c a <;> cases testForms f a <;> decide

theorem blocked_clauses {n : Nat} {es : List Event} {a : Bits}
    (h : EventListValid n es) (len : a.length=n) :
    blocked es a= !testForms (es.map Event.clause) a := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (e.blocked a || blocked es a)= !(formClauseTest e.clause a && testForms (es.map Event.clause) a)
    rw [event_blocked_exact (h e (by simp)) len,ih (fun t ht => h t (by simp [ht]))]
    cases formClauseTest e.clause a <;> cases testForms (es.map Event.clause) a <;> decide

theorem forms_dedup_exact (f : FormCNF) (a : Bits) :
    testForms f.eraseDups a=testForms f a := by
  apply Bool.eq_iff_iff.mpr
  simp [testForms,List.all_eq_true]

def minimizeEvents (n : Nat) (f : FormCNF) : FormCNF :=
  (maximalEvents n f.eraseDups).map Event.clause

theorem dedup_bounded {n : Nat} {f : FormCNF} (h : FormBounded n f) :
    FormBounded n f.eraseDups := fun c hc l hl => h c (List.mem_eraseDups.mp hc) l hl

theorem minimize_events_bounded {n : Nat} {f : FormCNF} (h : FormBounded n f) :
    FormBounded n (minimizeEvents n f) := by
  intro c hc l hl
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  exact (maximal_events_valid (dedup_bounded h) t ht).2.1 l hl

theorem minimize_events_exact {n : Nat} {f : FormCNF} {a : Bits}
    (h : FormBounded n f) (len : a.length=n) :
    testForms (minimizeEvents n f) a=testForms f a := by
  have e := maximal_events_exact (dedup_bounded h) len
  rw [blocked_clauses (maximal_events_valid (dedup_bounded h)) len,forms_dedup_exact] at e
  change (!testForms (minimizeEvents n f) a)=(!testForms f a) at e
  cases h1 : testForms (minimizeEvents n f) a <;> cases h2 : testForms f a <;> simp_all

def dominatedCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  orderedCount n rs (minimizeEvents n f)

theorem dominated_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    dominatedCount n rs f=Int.ofNat (countForms n rs f) := by
  rw [dominatedCount,ordered_count_exact hr (minimize_events_bounded hf),
    count_forms_exact hr (minimize_events_bounded hf),count_forms_exact hr hf]
  unfold accepted
  congr 2
  apply List.filter_congr
  intro w hw
  rw [minimize_events_exact hf (ParityProjection.word_length hw)]

end PvsNP.CNF.Affine

namespace PvsNP.CNF.Affine

def IncomparableEvents (es : List Event) : Prop :=
  es.Pairwise (fun e t => subsetSpace e.space t.space=false ∧ subsetSpace t.space e.space=false)

theorem insert_event_antichain {es : List Event} (h : IncomparableEvents es) (e : Event) :
    IncomparableEvents (insertEvent e es) := by
  unfold insertEvent
  split
  · exact h
  next no =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,h.filter _⟩
    intro t ht
    obtain ⟨mem,keep⟩ := List.mem_filter.mp ht
    have a : subsetSpace e.space t.space=false := Bool.eq_false_iff.mpr
      (fun yes => no (List.any_eq_true.mpr ⟨t,mem,yes⟩))
    exact ⟨a,by simpa using keep⟩

theorem maximal_events_antichain (n : Nat) (f : FormCNF) :
    IncomparableEvents (maximalEvents n f) := by
  induction f with
  | nil => exact List.Pairwise.nil
  | cons c f ih =>
    unfold maximalEvents
    cases makeEvent n c
    · exact ih
    · exact insert_event_antichain ih _

theorem insert_event_length (e : Event) (es : List Event) :
    (insertEvent e es).length≤es.length+1 := by
  unfold insertEvent
  split
  · omega
  · simp only [List.length_cons]
    have h := List.length_filter_le (fun t => !subsetSpace t.space e.space) es
    omega

theorem maximal_events_length (n : Nat) (f : FormCNF) :
    (maximalEvents n f).length≤f.length := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c f ih =>
    unfold maximalEvents
    cases makeEvent n c
    · simp only [List.length_cons]; omega
    · next e =>
      have h := insert_event_length e (maximalEvents n f)
      simp only [List.length_cons]
      omega

theorem minimize_events_length (n : Nat) (f : FormCNF) :
    (minimizeEvents n f).length≤f.length := by
  unfold minimizeEvents
  rw [List.length_map]
  have h := (PvsNP.CutRank.nodup_unique f).length_le_of_subset
    (fun c hc => List.mem_eraseDups.mp hc)
  exact Nat.le_trans (maximal_events_length n _) h

def dominatedResidual (cap n : Nat) (p : Plan) (f : Formula) : Int :=
  dominatedCount p.freeCount [] (compileForms p.forms (nonlinear cap n f))

theorem dominated_residual_exact (cap n : Nat) (p : Plan) (f : Formula) :
    dominatedResidual cap n p f=Int.ofNat (countResidual cap n p f) :=
  dominated_count_exact (by simp [Bounded]) (compiled_forms_bounded p _)

def dominatedSAT (cap n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    if test f (ParityProjection.value (p.run [])) then true
    else dominatedResidual cap n p f>0

theorem dominated_sat_equiv (cap n : Nat) (f : Formula) :
    dominatedSAT cap n f=frontierSAT cap n f := by
  unfold dominatedSAT frontierSAT
  split
  · rfl
  · cases e : buildPlan n (extract cap n f)
    · rfl
    · next p =>
      change (if test f (ParityProjection.value (p.run [])) then true else (dominatedResidual cap n p f>0 : Bool))=
        (if test f (ParityProjection.value (p.run [])) then true else (orderedResidual cap n p f>0 : Bool))
      rw [dominated_residual_exact,ordered_residual_exact]

def decideDominated (cap : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  dominatedSAT cap (compactNames g).length (compactCNF g)

theorem decide_dominated_correct (cap : Nat) (f : Formula) :
    decideDominated cap f=true ↔ Satisfiable f := by
  unfold decideDominated
  rw [dominated_sat_equiv]
  exact decide_frontier_correct cap f

end PvsNP.CNF.Affine
