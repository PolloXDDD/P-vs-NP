import PvsNP.AffineInference

/-! Cardinality certificates after propagation. The union bound can
certify satisfiability without performing signed contraction. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open ParityProjection (words)

theorem restrict_length (n : Nat) (p : Space) (es : Events) :
    (restrict n p es).length≤es.length :=
  List.length_filterMap_le _ _

theorem propagate_length {n fuel : Nat} {p q : Problem} (hp : p.Valid n)
    (e : propagate n fuel p=some q) :
    q.2.length≤p.2.length ∧ q.1.key.free≤p.1.key.free := by
  induction fuel generalizing p q with
  | zero => cases e; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ fuel ih =>
    obtain ⟨p,es⟩ := p
    obtain ⟨hv,hlen,_⟩ := selected_info p hp.2
    rw [propagate] at e
    split at e
    · contradiction
    · cases ec : candidate n p (selected n p es) with
      | none =>
        rw [ec] at e
        cases e
        exact ⟨hlen,Nat.le_refl _⟩
      | some t =>
        rw [ec] at e
        obtain ⟨s,hs,d⟩ := candidate_exists ec
        have ht := difference_valid hp.1 (hv s hs) d
        have dim := difference_dimension hp.1 (hv s hs) d
        obtain ⟨h1,h2⟩ := ih ⟨ht,restrict_valid ht hv⟩ e
        have h3 := restrict_length n t (selected n p es)
        dsimp only at h1 h2 hlen dim ⊢
        exact ⟨by omega,by omega⟩

theorem prepare_length {n : Nat} {rs : System} {f : FormCNF} {p : Problem}
    (hr : Bounded n rs) (hf : FormBounded n f)
    (e : prepare n rs f=some p) : p.2.length≤f.length ∧ p.1.key.free≤n := by
  unfold prepare at e
  cases ep : normalizeSpace n rs with
  | none => simp [ep] at e
  | some t =>
    rw [ep] at e
    obtain ⟨ht,_,dim⟩ := normalize_space_valid hr ep
    have hv := events_valid hf
    obtain ⟨h1,h2⟩ := propagate_length (p:=(t,restrict n t (events n f)))
      ⟨ht,restrict_valid ht hv⟩ e
    have h3 := restrict_length n t (events n f)
    have h4 : (events n f).length≤f.length := by
      rw [events,List.length_map]
      exact maximal_events_length n f
    dsimp only at h1 h2
    exact ⟨by omega,by omega⟩

def mass (es : Events) : Nat := (es.map fun s => 2^s.key.free).sum

theorem filter_or_le {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter (fun x => p x || q x)).length≤(xs.filter p).length+(xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases ep : p x <;> cases eq : q x <;> simp [ep,eq] <;> omega

theorem hit_cardinality {n : Nat} {es : Events} (he : Valid n es) :
    ((words n).filter (hit es)).length≤mass es := by
  induction es with
  | nil => simp [hit,mass]
  | cons s es ih =>
    have ht := ih (fun t ht => he t (by simp [ht]))
    have le := filter_or_le (words n) (systemTest s.basis) (hit es)
    change ((words n).filter (fun a => systemTest s.basis a || hit es a)).length≤
      2^s.key.free+mass es
    rw [←models,models_length (he s (by simp))] at le
    omega

theorem allowed_count_positive {n : Nat} {p : Problem}
    (hp : p.Valid n) (h : mass p.2<2^p.1.key.free) :
    ∃ a : Bits,a.length=n ∧ allowed p a=true := by
  apply Classical.byContradiction
  intro no
  have sub : models n p.1 ⊆ (words n).filter (hit p.2) := by
    intro a ha
    obtain ⟨len,m⟩ := (mem_models n p.1 a).mp ha
    have hm := (system_test_exact _ _).mpr m
    have blocked : hit p.2 a=true := by
      cases e : hit p.2 a
      · exact False.elim (no ⟨a,len,by simp [allowed,hm,e]⟩)
      · rfl
    exact List.mem_filter.mpr ⟨by rw [←len]; exact InterfaceTable.mem_words a,blocked⟩
  have le := (models_nodup n p.1).length_le_of_subset sub
  rw [models_length hp.1] at le
  have b := hit_cardinality hp.2
  omega

def early (p : Problem) : Bool := mass p.2 < 2^p.1.key.free

theorem early_positive {n : Nat} {p : Problem} (hp : p.Valid n)
    (h : early p=true) : 0<countForms n p.1.basis (clauses p.2) := by
  have h' : mass p.2<2^p.1.key.free := by simpa [early] using h
  obtain ⟨a,len,yes⟩ := allowed_count_positive hp h'
  rw [count_forms_exact hp.1.1 (clauses_bounded hp.2)]
  apply List.length_pos_iff.mpr
  intro zero
  have mem : a∈accepted n p.1.basis (clauses p.2) := by
    apply List.mem_filter.mpr
    refine ⟨by rw [←len]; exact InterfaceTable.mem_words a,?_⟩
    rw [clauses_exact]
    exact yes
  rw [zero] at mem
  contradiction

theorem reduced_mass {n : Nat} {p : Problem}
    (hp : p.Valid n) (hc : Contained n p) (hr : Reduced n p) :
    4*mass p.2≤p.2.length*2^p.1.key.free := by
  have le : ∀ s∈p.2,4*2^s.key.free≤2^p.1.key.free := by
    intro s hs
    have d := reduced_codim hp hc hr hs
    have e := Nat.pow_le_pow_right (by decide : 0<2) d
    rw [Nat.pow_succ,Nat.pow_succ] at e
    omega
  generalize eq : p.2=es at le ⊢
  clear eq
  induction es with
  | nil => simp [mass]
  | cons s es ih =>
    have a := le s (by simp)
    have b := ih (fun t ht => le t (by simp [ht]))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at *
    rw [Nat.mul_add,Nat.add_mul]
    omega

/-- A reduced problem with at most three surviving events is necessarily
satisfiable: each event covers at most a quarter of its affine base. -/
theorem reduced_three_early {n : Nat} {p : Problem}
    (hp : p.Valid n) (hc : Contained n p) (hr : Reduced n p)
    (small : p.2.length≤3) : early p=true := by
  have b := reduced_mass hp hc hr
  have le := Nat.mul_le_mul_right (2^p.1.key.free) small
  have pos : 0<(2:Nat)^p.1.key.free := Nat.pow_pos (by decide)
  apply decide_eq_true
  omega

def inferredDecision (n : Nat) (rs : System) (f : FormCNF) : Bool :=
  match prepare n rs f with
  | none => false
  | some p => if early p then true else (fusedOrderedCount n p.1.basis (clauses p.2)>0)

theorem inferred_decision_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    inferredDecision n rs f=true ↔ countForms n rs f>0 := by
  have e := inferred_count_exact hr hf
  have h := (prepare_info hr hf).1
  unfold inferredDecision
  unfold inferredCount at e
  cases ep : prepare n rs f with
  | none =>
    rw [ep] at e
    change Int.ofNat 0=Int.ofNat (countForms n rs f) at e
    have z := Int.ofNat.inj e
    simp only [Bool.false_eq_true, false_iff]
    omega
  | some p =>
    have hp := h p ep
    rw [ep] at e
    change fusedOrderedCount n p.1.basis (clauses p.2)=Int.ofNat (countForms n rs f) at e
    have count := fused_ordered_exact hp.1.1 (clauses_bounded hp.2)
    have same := Int.ofNat.inj (count.symm.trans e)
    change (if early p then true else Decidable.decide (fusedOrderedCount n p.1.basis (clauses p.2)>0))=true ↔ _
    split
    next yes =>
      exact ⟨fun _ => same ▸ early_positive hp yes,fun _ => rfl⟩
    next no =>
      rw [decide_eq_true_eq,e]
      exact Int.natCast_pos

/-- With at most three clauses, exact affine union inference alone
decides the problem. This is a structural special case, not a bound
on the residual size of arbitrary formulas. -/
theorem three_events_no_contraction {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (small : f.length≤3) :
    (prepare n rs f).isSome=true ↔ countForms n rs f>0 := by
  obtain ⟨hv,hred,_⟩ := prepare_info hr hf
  have exactD := inferred_decision_exact hr hf
  unfold inferredDecision at exactD
  cases e : prepare n rs f with
  | none =>
    rw [e] at exactD
    exact exactD
  | some p =>
    obtain ⟨contained,reduced⟩ := hred p e
    have sz := (prepare_length hr hf e).1
    have yes := reduced_three_early (hv p e) contained reduced (Nat.le_trans sz small)
    rw [e] at exactD
    simpa [yes] using exactD

def inferredSAT (cap n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    if test f (ParityProjection.value (p.run [])) then true
    else inferredDecision p.freeCount [] (compileForms p.forms (nonlinear cap n f))

theorem inferred_sat_equiv (cap n : Nat) (f : Formula) :
    inferredSAT cap n f=fusedSAT cap n f := by
  unfold inferredSAT fusedSAT
  split
  · rfl
  · cases e : buildPlan n (extract cap n f)
    · rfl
    · next p =>
      change (if test f (ParityProjection.value (p.run [])) then true else inferredDecision p.freeCount [] (compileForms p.forms (nonlinear cap n f)))=
        (if test f (ParityProjection.value (p.run [])) then true else (fusedResidual cap n p f>0 : Bool))
      split
      · rfl
      · apply Bool.eq_iff_iff.mpr
        rw [inferred_decision_exact (by simp [Bounded]) (compiled_forms_bounded p _),
          fused_residual_exact]
        change countForms p.freeCount [] (compileForms p.forms (nonlinear cap n f))>0 ↔ _
        simp [countResidual]

def decideInferred (cap : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  inferredSAT cap (compactNames g).length (compactCNF g)

theorem decide_inferred_correct (cap : Nat) (f : Formula) :
    decideInferred cap f=true ↔ Satisfiable f := by
  unfold decideInferred
  rw [inferred_sat_equiv]
  exact decide_fused_correct cap f

end PvsNP.CNF.Affine.Union
