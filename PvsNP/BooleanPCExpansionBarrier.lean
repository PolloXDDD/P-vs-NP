import PvsNP.BooleanPCGlobalInvariant

/-! Boundary expansion gives a degree barrier for the actual
numbered Boolean polynomial-calculus checker. This is a
kernel-checked deterministic implication about a supplied
expanding formula, not a probabilistic expander-existence
proof and not a lower bound on unrestricted SAT algorithms. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Triangular (zero add)

def ExpansionInvariant {n r D : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (d : Nat) (rows : List Poly) : Prop :=
  ∀ p∈rows,degreeOK n d p=true ∧ globalReduce plan p=zero

theorem expansion_raw {n r a b D d : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (bd : BooleanPolynomial.Bounded n f) (ex : BoundaryExpansion n f r a b)
    (apos : 0<a) (budget : 2*b*D≤a*r) (rpos : 0<r) (margin : d+1≤D)
    {rows : List Poly} (inv : ExpansionInvariant plan d rows)
    {s : Step} {p : Poly} (h : raw n d f rows s=some p) :
    Fits n p ∧ globalReduce plan p=zero := by
  cases s with
  | input i =>
    simp only [raw] at h
    cases e : f[i]? with
    | none => simp [e] at h
    | some c =>
      rw [e] at h
      change (if (InterfaceTable.clauseScope c).length≤d then some (clauseFalse n c) else none)=some p at h
      split at h
      next guard =>
        have eq := Option.some.inj h
        subst p
        have il := (List.getElem?_eq_some_iff.mp e).1
        have ce : clauseAt f i=c := by simp [clauseAt,e]
        have cap : (InterfaceTable.clauseScope (clauseAt f i)).length≤D := by
          rw [ce]
          omega
        have z := global_axiom plan bd ex apos budget rpos il cap
        rw [ce] at z
        exact ⟨fits_clause_false _ _,z⟩
      next => contradiction
  | add i j =>
    simp only [raw] at h
    cases e : rows[i]? with
    | none => simp [e] at h
    | some x =>
      cases g : rows[j]? with
      | none => simp [e,g] at h
      | some y =>
        simp [e,g] at h
        subst p
        obtain ⟨xc,xz⟩ := inv x (List.mem_of_getElem? e)
        obtain ⟨yc,yz⟩ := inv y (List.mem_of_getElem? g)
        exact ⟨fits_append' (degreeOK_fits xc) (degreeOK_fits yc),by
          rw [global_linear,xz,yz,Triangular.add_zero]⟩
  | multiply i l =>
    simp only [raw] at h
    cases e : rows[i]? with
    | none => simp [e] at h
    | some x =>
      rw [e] at h
      change (if l.index<n then some (mul x (literalFalse n l)) else none)=some p at h
      split at h
      next hl =>
        have eq := Option.some.inj h
        subst p
        obtain ⟨xc,xz⟩ := inv x (List.mem_of_getElem? e)
        exact ⟨fits_mul (degreeOK_fits xc) (fits_literal _ _),
          global_literal_zero plan bd ex apos budget margin xc hl xz⟩
      next => contradiction

theorem expansion_next {n r a b D d : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (bd : BooleanPolynomial.Bounded n f) (ex : BoundaryExpansion n f r a b)
    (apos : 0<a) (budget : 2*b*D≤a*r) (rpos : 0<r) (margin : d+1≤D)
    {rows : List Poly} (inv : ExpansionInvariant plan d rows)
    {s : Step} {p : Poly} (h : next n d f rows s=some p) :
    degreeOK n d p=true ∧ globalReduce plan p=zero := by
  unfold next at h
  cases e : raw n d f rows s with
  | none => simp [e] at h
  | some q =>
    rw [e] at h
    change (if degreeOK n d (reduce q) then some (reduce q) else none)=some p at h
    split at h
    next cap =>
      have eq := Option.some.inj h
      subst p
      obtain ⟨qf,qz⟩ := expansion_raw plan bd ex apos budget rpos margin inv e
      exact ⟨cap,(global_equiv plan (fits_reduce qf) qf (reduce_equiv n q)).trans qz⟩
    next => contradiction

theorem expansion_replay {n r a b D d : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (bd : BooleanPolynomial.Bounded n f) (ex : BoundaryExpansion n f r a b)
    (apos : 0<a) (budget : 2*b*D≤a*r) (rpos : 0<r) (margin : d+1≤D)
    {rows out : List Poly} {ss : List Step} (inv : ExpansionInvariant plan d rows)
    (h : replay n d f ss rows=some out) : ExpansionInvariant plan d out := by
  induction ss generalizing rows with
  | nil => simp [replay] at h; subst out; exact inv
  | cons s ss ih =>
    simp only [replay] at h
    cases e : next n d f rows s with
    | none => simp [e] at h
    | some p =>
      rw [e] at h
      change replay n d f ss (rows++[p])=some out at h
      apply ih ?_ h
      intro q hq
      rcases List.mem_append.mp hq with old|new
      · exact inv q old
      · have eq : q=p := by simpa using new
        subst q
        exact expansion_next plan bd ex apos budget rpos margin inv e

/-- Every verified refutation of a formula with the specified
boundary expansion exceeds the degree budget. Ratios are
represented by natural integers a,b: a|S| ≤ b|∂S| for |S|≤r.
The one-layer margin is included explicitly. -/
theorem expansion_no_refutation {n r a b d : Nat} {f : Formula}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (rpos : 0<r)
    (budget : 2*b*(d+1)≤a*r) (ss : List Step) :
    Calculus.verify n d f ss=false := by
  cases h : Calculus.verify n d f ss
  · rfl
  · obtain ⟨bd,ok⟩ := Bool.and_eq_true_iff.mp h
    have bnd := (Refutation.bounded_check_iff n f).mp bd
    let plan := makeSupportPlan ex apos budget
    cases e : replay n d f ss [] with
    | none => simp [e] at ok
    | some out =>
      rw [e] at ok
      have mem := List.contains_iff_mem.mp ok
      have inv := expansion_replay plan bnd ex apos budget rpos (Nat.le_refl _)
        (by simp [ExpansionInvariant]) e
      exact False.elim (global_one_nonzero plan ex apos (inv (constant n 1) mem).2)

theorem expansion_no_variable_refutation {n r a b d : Nat} {f : Formula}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (rpos : 0<r)
    (budget : 2*b*(d+1)≤a*r) (ss : List Step) :
    variableVerify n d f ss=false := by
  simp [variableVerify,expansion_no_refutation ex apos rpos budget ss]

/-- The proof-producing degree closure detector has the same
barrier. This applies to its arbitrary legal combinations,
including products made legal by cancellation of overflow. -/
theorem expansion_detect_false {n r a b d : Nat} {f : Formula}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (rpos : 0<r)
    (budget : 2*b*(d+1)≤a*r) : detect n d f=false := by
  cases h : detect n d f
  · rfl
  · obtain ⟨ss,ok⟩ := variable_detect_iff.mp h
    rw [expansion_no_variable_refutation ex apos rpos budget ss] at ok
    contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
