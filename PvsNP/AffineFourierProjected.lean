import PvsNP.AffineFourierKernel

/-! Eliminate frequencies which cannot be canceled by any remaining
clause. This is exact for the final scalar, not equality of the
intermediate truth functions. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient constant)

def projectedStep (n : Nat) (c : List FormLiteral) (f : FormCNF) (p : Poly) : Poly :=
  prune (keep (suffixKernel n f)) (mul p (clauseNumerator n c))

def projected (n : Nat) : FormCNF → Poly → Poly
  | [],p => p
  | c::f,p => projected n f (projectedStep n c f p)

theorem projected_contract {n : Nat} {f : FormCNF} {p : Poly}
    (hf : FormBounded n f) (hp : BooleanPolynomial.Fits n p) :
    coefficient (List.replicate n false) (projected n f p)=
      coefficient (List.replicate n false) (mul p (formulaProduct n f)) := by
  have hz : (List.replicate n false).length=n := by simp
  induction f generalizing p with
  | nil =>
    change coefficient (List.replicate n false) p=coefficient (List.replicate n false) (mul p (constant n 1))
    apply coefficient_ext hz hp (fits_mul hp (BooleanPolynomial.fits_constant _ _))
    intro a len
    rw [eval_mul,eval_constant,Int.mul_one]
  | cons c f ih =>
    have hc : ∀ l∈c,l.1.1.length≤n := fun l hl => hf c (by simp) l hl
    have ht : FormBounded n f := fun d hd l hl => hf d (by simp [hd]) l hl
    have hcp := clause_numerator_fits hc
    have hm := fits_mul hp hcp
    rw [projected]
    unfold projectedStep
    rw [ih ht (prune_fits hm)]
    rw [suffix_prune_exact ht hm]
    change coefficient (List.replicate n false) (mul (mul p (clauseNumerator n c)) (formulaProduct n f))=
      coefficient (List.replicate n false) (mul p (mul (clauseNumerator n c) (formulaProduct n f)))
    have hfp := formula_product_fits ht
    apply coefficient_ext hz (fits_mul hm hfp) (fits_mul hp (fits_mul hcp hfp))
    intro a len
    simp only [eval_mul,Int.mul_assoc]

def projectedZero (n : Nat) (rs : System) (f : FormCNF) : Int :=
  coefficient (List.replicate n false)
    (projected n f (prune (keep (suffixKernel n f)) (rowProduct n rs)))

theorem projected_zero_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    projectedZero n rs f=zeroMode n rs f := by
  unfold projectedZero zeroMode numerator
  have hp := row_product_fits hr
  rw [projected_contract hf (prune_fits hp),suffix_prune_exact hf hp]

def projectedCount (n : Nat) (rs : System) (f : FormCNF) : Int :=
  ((2:Int)^n*projectedZero n rs f)/((2:Int)^(rs.length+degree f))

theorem projected_count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    projectedCount n rs f=Int.ofNat (countForms n rs f) := by
  unfold projectedCount
  rw [projected_zero_exact hr hf]
  exact count_exact hr hf

/-- Instrument only the retained key width; multiplication can
temporarily form more raw products. -/
def trace (n : Nat) : FormCNF → Poly → List Poly
  | [],p => [p]
  | c::f,p => p::trace n f (projectedStep n c f p)

end PvsNP.CNF.Affine.Fourier
