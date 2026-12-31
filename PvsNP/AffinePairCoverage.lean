import PvsNP.AffineOverlap

/-! Certified exact second-order inclusion-exclusion when triple
intersections are absent. The test uses only affine intersections. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open ParityProjection (words)

theorem count_prepared {n : Nat} {rs : System} {f : FormCNF} {p : Problem}
    (hr : Bounded n rs) (hf : FormBounded n f) (e : prepare n rs f=some p) :
    countForms n p.1.basis (clauses p.2)=countForms n rs f := by
  have h := inferred_count_exact hr hf
  unfold inferredCount at h
  rw [e] at h
  change fusedOrderedCount n p.1.basis (clauses p.2)=Int.ofNat (countForms n rs f) at h
  have hp := (prepare_info hr hf).1 p e
  rw [fused_ordered_exact hp.1.1 (clauses_bounded hp.2)] at h
  exact Int.ofNat.inj h

theorem count_no_base {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (e : prepare n rs f=none) :
    countForms n rs f=0 := by
  have h := inferred_count_exact hr hf
  unfold inferredCount at h
  rw [e] at h
  exact (Int.ofNat.inj (show Int.ofNat 0=Int.ofNat (countForms n rs f) from h)).symm

def fourDecision (n : Nat) (rs : System) (f : FormCNF) : Bool :=
  match prepare n rs f with
  | none => false
  | some p => overlapEarly n p

theorem four_events_no_contraction {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (small : f.length≤4) :
    fourDecision n rs f=true ↔ countForms n rs f>0 := by
  unfold fourDecision
  cases e : prepare n rs f with
  | none => simp [count_no_base hr hf e]
  | some p =>
    have h := prepare_info hr hf
    obtain ⟨hc,red⟩ := h.2.1 p e
    rw [←count_prepared hr hf e]
    exact reduced_four (h.1 p e) hc red (Nat.le_trans (prepare_length hr hf e).1 small)

def disjointList (n : Nat) : Events → Bool
  | [] => true
  | s::es => maxOverlap n s es==0 && disjointList n es

theorem disjoint_mass {n : Nat} {es : Events} (he : Valid n es)
    (h : disjointList n es=true) : card n (hit es)=mass es := by
  apply tree_bound_equal_mass he
  induction es with
  | nil => rfl
  | cons s es ih =>
    obtain ⟨z,tail⟩ := Bool.and_eq_true_iff.mp h
    have e : maxOverlap n s es=0 := beq_iff_eq.mp z
    change 2^s.key.free-maxOverlap n s es+treeBound n es=2^s.key.free+mass es
    rw [e,Nat.sub_zero,ih (fun t ht => he t (by simp [ht])) tail]

/-- The intersection of a head event with each later event is a
pair-intersection list. Absence of triple intersections is equivalent
to pairwise disjointness of all these lists, checked recursively. -/
def noTriples (n : Nat) : Events → Bool
  | [] => true
  | s::es => disjointList n (restrict n s es) && noTriples n es

def pairCount (n : Nat) : Events → Nat
  | [] => 0
  | s::es => 2^s.key.free+pairCount n es-mass (restrict n s es)

theorem pair_count_exact {n : Nat} {es : Events} (he : Valid n es)
    (h : noTriples n es=true) : pairCount n es=card n (hit es) := by
  induction es with
  | nil => change 0=((words n).filter (fun _ => false)).length; rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    obtain ⟨dis,tail⟩ := Bool.and_eq_true_iff.mp h
    have ex := disjoint_mass (restrict_valid hs ht) dis
    have ex' : card n (hit (restrict n s es))=card n (fun a => systemTest s.basis a && hit es a) :=
      card_congr fun _ len => restrict_exact hs ht len
    have eq := union_card n (systemTest s.basis) (hit es)
    change card n (hit (s::es))+card n (fun a => systemTest s.basis a && hit es a)=
      card n (systemTest s.basis)+card n (hit es) at eq
    rw [show card n (systemTest s.basis)=2^s.key.free from models_length hs,
      ←ex',ex,←ih ht tail] at eq
    change 2^s.key.free+pairCount n es-mass (restrict n s es)=card n (hit (s::es))
    omega

/-- Return an exact residual count when the second-order certificate
succeeds. The none branch deliberately makes no claim. -/
def certifiedPairCount (n : Nat) (p : Problem) : Option Nat :=
  if noTriples n p.2 then some (2^p.1.key.free-pairCount n p.2) else none

theorem certified_pair_count_exact {n : Nat} {p : Problem} {k : Nat}
    (hp : p.Valid n) (hc : Contained n p) (e : certifiedPairCount n p=some k) :
    k=countForms n p.1.basis (clauses p.2) := by
  unfold certifiedPairCount at e
  split at e
  next yes =>
    have eq := pair_count_exact hp.2 yes
    have cp := allowed_card_exact hp hc
    have em := Option.some.inj e
    rw [allowed_count hp]
    omega
  next => contradiction

/-- Use the density certificate, an exact disjoint-pair count when
available, and finally the general exact frontier. -/
def overlapDecision (n : Nat) (rs : System) (f : FormCNF) : Bool :=
  match prepare n rs f with
  | none => false
  | some p =>
    if overlapEarly n p then true else
    if mass p.2≤2^p.1.key.free then false else
    match certifiedPairCount n p with
    | some k => k>0
    | none => fusedOrderedCount n p.1.basis (clauses p.2)>0

theorem overlap_decision_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    overlapDecision n rs f=true ↔ countForms n rs f>0 := by
  unfold overlapDecision
  cases e : prepare n rs f with
  | none => simp [count_no_base hr hf e]
  | some p =>
    have hh := prepare_info hr hf
    have hp := hh.1 p e
    have hc := (hh.2.1 p e).1
    rw [←count_prepared hr hf e]
    change (if overlapEarly n p then true else if mass p.2≤2^p.1.key.free then false else
      match certifiedPairCount n p with
      | some k => Decidable.decide (k>0)
      | none => Decidable.decide (fusedOrderedCount n p.1.basis (clauses p.2)>0))=true ↔ _
    split
    next yes =>
      exact ⟨fun _ => overlap_early_positive hp hc yes,fun _ => rfl⟩
    next no =>
      split
      next small =>
        have h := overlap_exact_small_mass hp hc small
        simp only [Bool.false_eq_true, false_iff]
        exact fun pos => no (h.mpr pos)
      next _ =>
        cases ep : certifiedPairCount n p with
        | some k =>
          rw [certified_pair_count_exact hp hc ep]
          change Decidable.decide (countForms n p.1.basis (clauses p.2)>0)=true ↔ _
          simp
        | none =>
          change Decidable.decide (fusedOrderedCount n p.1.basis (clauses p.2)>0)=true ↔ _
          rw [decide_eq_true_eq,fused_ordered_exact hp.1.1 (clauses_bounded hp.2)]
          exact Int.natCast_pos

end PvsNP.CNF.Affine.Union

namespace PvsNP.CNF.Affine.Union

def overlapSAT (cap n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    if test f (ParityProjection.value (p.run [])) then true
    else overlapDecision p.freeCount [] (compileForms p.forms (nonlinear cap n f))

theorem overlap_sat_equiv (cap n : Nat) (f : Formula) :
    overlapSAT cap n f=inferredSAT cap n f := by
  unfold overlapSAT inferredSAT
  split
  · rfl
  · cases e : buildPlan n (extract cap n f)
    · rfl
    · next p =>
      change (if test f (ParityProjection.value (p.run [])) then true else
          overlapDecision p.freeCount [] (compileForms p.forms (nonlinear cap n f)))=
        (if test f (ParityProjection.value (p.run [])) then true else
          inferredDecision p.freeCount [] (compileForms p.forms (nonlinear cap n f)))
      split
      · rfl
      · apply Bool.eq_iff_iff.mpr
        rw [overlap_decision_exact (by simp [Bounded]) (compiled_forms_bounded p _),
          inferred_decision_exact (by simp [Bounded]) (compiled_forms_bounded p _)]

def decideOverlap (cap : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  overlapSAT cap (compactNames g).length (compactCNF g)

theorem decide_overlap_correct (cap : Nat) (f : Formula) :
    decideOverlap cap f=true ↔ Satisfiable f := by
  unfold decideOverlap
  rw [overlap_sat_equiv]
  exact decide_inferred_correct cap f

/-- Number of intersection requests in a full triangular scan of m
events. Both treeBound and disjointList use this scan (the latter
can stop earlier). This is not a machine-transition bound. -/
def pairChecks : Nat → Nat
  | 0 => 0
  | m+1 => m+pairChecks m

theorem pair_checks_exact (m : Nat) : 2*pairChecks m+m=m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 2*(m+pairChecks m)+(m+1)=(m+1)*(m+1)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_add m m 1,Nat.mul_one]
    omega

end PvsNP.CNF.Affine.Union
