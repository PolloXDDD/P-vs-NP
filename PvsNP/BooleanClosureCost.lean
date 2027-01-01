import PvsNP.BooleanClosureFull

/-! Explicit dimensions for the closure computation. These bounds
are structural, not a costed simulation of Lean's list operations
by the original machine model. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

theorem high_basis_bound (n d : Nat) : (highBasis n d).length≤(n+1)^(d+1) :=
  Nat.le_trans (List.length_filter_le _ _) (basis_count n (d+1))

theorem literal_count (n : Nat) : (literals n).length=2*n := by
  have aux (xs : List Nat) : (xs.flatMap fun i => ([⟨i,false⟩,⟨i,true⟩] : List Literal)).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih]; omega
  rw [literals,aux,List.length_range]

theorem candidates_count (n d : Nat) (ps : List Poly) :
    (candidates n d ps).length≤2*n*ps.length := by
  have aux (ls : List Literal) :
      (ls.flatMap (consequences n d ps)).length≤ls.length*ps.length := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      have bound := consequence_count n d ps l
      omega
  simpa [candidates,literal_count] using aux (literals n)

theorem final_dimension {n d : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f) :
    (finalBasis n d f).length≤(n+1)^d :=
  Nat.le_trans (basis_count_bound (final_spec (d := d) bd).1) (basis_count n d)

theorem iteration_budget (n d : Nat) : (basis n d).length+1≤(n+1)^d+1 :=
  Nat.add_le_add_right (basis_count n d) 1

theorem fixed_round_candidates {n d : Nat} {ps : List Poly} (h : BasisOK n d ps) :
    (candidates n d ps).length≤2*n*(n+1)^d :=
  Nat.le_trans (candidates_count n d ps) (Nat.mul_le_mul_left _ (Nat.le_trans (basis_count_bound h) (basis_count n d)))

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
