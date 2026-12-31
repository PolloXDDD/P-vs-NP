import PvsNP.ResolutionProof
import PvsNP.BooleanRefutation

/-! Each local resolution inference is a factored algebraic identity.
Its factors are the stripped parent clauses, not expanded monomial
lists. These identities apply also when a parent repeats its pivot. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (holds has strip resolve)
open BooleanPolynomial
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def assignment (a : Bits) : Nat → Bool := fun i => a[i]?.getD false

theorem clause_sat_holds (a : Bits) (c : Clause) :
    clauseSat a c=true ↔ holds (assignment a) c := by
  simp [clauseSat,litSat,holds,assignment,List.any_eq_true]

theorem clause_split (a : Bits) (x : Nat) (c : Clause) :
    clauseSat a c=(clauseSat a (strip x c) || has x (assignment a x) c) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,clause_sat_holds,clause_sat_holds]
  have same : VariableElimination.override (assignment a) x (assignment a x)=assignment a := by
    funext i
    by_cases h : i=x <;> simp [VariableElimination.override,h]
  conv => lhs; rw [←same]
  -- Only the assignment on the left is overridden.
  exact VariableElimination.holds_override (assignment a) x (assignment a x) c

theorem clause_resolve (a : Bits) (x : Nat) (p n : Clause) :
    clauseSat a (resolve x p n)=(clauseSat a (strip x p) || clauseSat a (strip x n)) := by
  simp [resolve,clauseSat,List.any_append]

def falseVal (a : Bits) (c : Clause) : Int := indicator (!clauseSat a c)

theorem resolve_identity (a : Bits) (x : Nat) (p n : Clause)
    (h : valid x p n=true) :
    falseVal a (resolve x p n)=
      falseVal a p*falseVal a (strip x n)+falseVal a n*falseVal a (strip x p) := by
  obtain ⟨pt,pf,nf,nt⟩ := (valid_iff x p n).mp h
  unfold falseVal
  rw [clause_resolve,clause_split a x p,clause_split a x n]
  cases bx : assignment a x <;> cases bp : clauseSat a (strip x p) <;>
    cases bn : clauseSat a (strip x n) <;> simp [pt,pf,nf,nt,indicator]

theorem strip_bounded {a : Bits} {x : Nat} {c : Clause}
    (h : ∀ l∈c,l.index<a.length) : ∀ l∈strip x c,l.index<a.length :=
  fun l hl => h l (List.mem_filter.mp hl).1

theorem resolve_bounded {a : Bits} {x : Nat} {p n : Clause}
    (hp : ∀ l∈p,l.index<a.length) (hn : ∀ l∈n,l.index<a.length) :
    ∀ l∈resolve x p n,l.index<a.length := by
  intro l hl
  exact (List.mem_append.mp hl).elim (fun h => strip_bounded hp l h) (fun h => strip_bounded hn l h)

/-- The two sides are equal in the Boolean quotient. This theorem
does not require the checker to build either expanded side. -/
theorem quotient_resolution (k x : Nat) (p n : Clause)
    (hp : ∀ l∈p,l.index<k) (hn : ∀ l∈n,l.index<k) (h : valid x p n=true) :
    normalize (sub (clauseFalse k (resolve x p n))
      (mul (clauseFalse k p) (clauseFalse k (strip x n)) ++
       mul (clauseFalse k n) (clauseFalse k (strip x p))))=[] := by
  apply (normal_zero_iff (fits_sub (fits_clause_false _ _) ?_)).mpr
  · intro a len
    subst k
    have hsp := strip_bounded (x := x) (a := a) hp
    have hsn := strip_bounded (x := x) (a := a) hn
    rw [eval_sub,eval_append,eval_mul (fits_clause_false _ _) (fits_clause_false _ _),
      eval_mul (fits_clause_false _ _) (fits_clause_false _ _),
      eval_clause_false a _ (resolve_bounded hp hn),
      eval_clause_false a p hp,eval_clause_false a n hn,
      eval_clause_false a _ hsp,eval_clause_false a _ hsn]
    have e := resolve_identity a x p n h
    unfold falseVal at e
    omega
  · intro t ht
    rcases List.mem_append.mp ht with hm|hm
    · exact fits_mul (fits_clause_false _ _) (fits_clause_false _ _) t hm
    · exact fits_mul (fits_clause_false _ _) (fits_clause_false _ _) t hm

end PvsNP.CNF.ResolutionProof
