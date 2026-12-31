import PvsNP.AffineFourierPeriodQuotient
import PvsNP.AffineFourierWork

/-! Guard the construction before expanding a clause or multiplying
spectra. Failure is not a SAT answer: the original exact solver is
the fallback. The cap bounds term-list lengths, not total time. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly constant normalize)

def cappedProduct (cap n : Nat) : FormCNF → Option Poly
  | [] => if 1≤cap then some (constant n 1) else none
  | c::f =>
    if 2^c.length+1≤cap then
      let l := clauseNumerator n c
      match cappedProduct cap n f with
      | none => none
      | some r => if l.length*r.length≤cap then some (mul l r) else none
    else none

theorem capped_product_exact {cap n : Nat} {f : FormCNF} {p : Poly}
    (h : cappedProduct cap n f=some p) : p=formulaProduct n f ∧ p.length≤cap := by
  induction f generalizing p with
  | nil =>
    simp only [cappedProduct] at h
    split at h
    next yes => cases h; exact ⟨rfl,by simpa [constant] using yes⟩
    next => contradiction
  | cons c f ih =>
    simp only [cappedProduct] at h
    split at h
    next yes =>
      cases e : cappedProduct cap n f with
      | none => simp [e] at h
      | some r =>
        have hr := ih e
        simp only [e] at h
        split at h
        next bound =>
          cases h
          exact ⟨by rw [formulaProduct,hr.1],Nat.le_trans (length_normalize _) (by simpa [raw_mul_length] using bound)⟩
        next => contradiction
    next => contradiction

def cappedSemanticSolve (cap : Nat) (triple : Bool) (n : Nat) (f : FormCNF) : Solved :=
  match cappedProduct cap n f with
  | none => quotientSolve triple n f
  | some p =>
    match buildPlan n (spectralRows (normalize p)) with
    | none => quotientSolve triple n f
    | some q =>
      let z := semanticSolve triple (pivotCount q) [] (quotientFormula q f)
      ⟨2^q.freeCount*z.count,z.witness.map (representative q)⟩

theorem capped_semantic_correct {n : Nat} {f : FormCNF} (hf : FormBounded n f)
    (cap : Nat) (triple : Bool) : (cappedSemanticSolve cap triple n f).Correct n [] f := by
  unfold cappedSemanticSolve
  cases e : cappedProduct cap n f with
  | none => exact quotient_solve_correct hf triple
  | some p =>
    rw [(capped_product_exact e).1]
    obtain ⟨q,hq⟩ := semantic_plan_exists hf
    change (match buildPlan n (semanticRows n f) with
      | none => quotientSolve triple n f
      | some q => let z := semanticSolve triple (pivotCount q) [] (quotientFormula q f)
                  ⟨2^q.freeCount*z.count,z.witness.map (representative q)⟩).Correct n [] f
    rw [hq]
    have h := semantic_quotient_solve_correct hf triple
    unfold semanticQuotientSolve at h
    rw [hq] at h
    exact h

end PvsNP.CNF.Affine.Fourier
