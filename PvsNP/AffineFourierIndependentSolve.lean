import PvsNP.AffineFourierIndependentWitness

/-! Rank-zero subtree cuts are solved independently. The division
by the full cube cardinality is exact, and a single Gaussian merge
reconstructs the two witnesses without exploring a joint SAT search. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def combineIndependent (n : Nat) (f g : FormCNF) (x y : Solved) : Solved :=
  ⟨(x.count*y.count)/2^n,do
    let a ← x.witness
    let b ← y.witness
    mergeWitness n f g a b⟩

theorem combine_independent_correct {n : Nat} {f g : FormCNF} {x y : Solved}
    (hf : FormBounded n f) (hg : FormBounded n g) (rank : cutRank n [] f g=0)
    (hx : x.Correct n [] f) (hy : y.Correct n [] g) :
    (combineIndependent n f g x y).Correct n [] (f++g) := by
  have prod := independent_count_product hf hg rank
  have pos : 0<(2:Nat)^n := Nat.pow_pos (by decide)
  have cnt : (x.count*y.count)/2^n=countForms n [] (f++g) := by
    rw [hx.1,hy.1,←prod,Nat.mul_comm,Nat.mul_div_cancel _ pos]
  refine ⟨cnt,?_,?_⟩
  · intro w h
    change (do let a ← x.witness; let b ← y.witness; mergeWitness n f g a b)=some w at h
    cases ex : x.witness with
    | none => simp [ex] at h
    | some a =>
      cases ey : y.witness with
      | none => simp [ex,ey] at h
      | some b =>
        change _ at h
        simp only [ex,ey] at h
        obtain ⟨len,ef,eg⟩ := merge_witness_valid hf hg h
        exact ⟨len,rfl,by rw [test_forms_append,ef,eg,(hx.2.1 a ex).2.2,(hy.2.1 b ey).2.2]; rfl⟩
  · change (do let a ← x.witness; let b ← y.witness; mergeWitness n f g a b)=none ↔
      (x.count*y.count)/2^n=0
    have zero : (x.count*y.count)/2^n=0 ↔ x.count=0 ∨ y.count=0 := by
      rw [cnt,←Nat.mul_eq_zero]
      have ee : x.count*y.count=2^n*countForms n [] (f++g) := by rw [hx.1,hy.1,prod]
      rw [ee,Nat.mul_eq_zero]
      simp
    rw [zero,←hx.2.2,←hy.2.2]
    cases ex : x.witness with
    | none => simp
    | some a =>
      cases ey : y.witness with
      | none => simp
      | some b =>
        obtain ⟨w,e⟩ := merge_witness_exists hf hg rank (hx.2.1 a ex).1 (hy.2.1 b ey).1
        simp [e]

def independentTreeSolve (triple : Bool) (n : Nat) : ClauseTree → Solved
  | .empty => quotientSolve triple n []
  | .leaf c => quotientSolve triple n [c]
  | .node l r =>
    if primalCutRank n [] l.flatten r.flatten=0 then
      combineIndependent n l.flatten r.flatten (independentTreeSolve triple n l)
        (independentTreeSolve triple n r)
    else quotientSolve triple n (l.flatten++r.flatten)

theorem independent_tree_correct {n : Nat} {t : ClauseTree} (hf : FormBounded n t.flatten) (triple : Bool) :
    (independentTreeSolve triple n t).Correct n [] t.flatten := by
  induction t with
  | empty => exact quotient_solve_correct hf triple
  | leaf c => exact quotient_solve_correct hf triple
  | node l r il ir =>
    have hl := bounded_left hf
    have hr := bounded_right hf
    simp only [independentTreeSolve]
    split
    next rank =>
      rw [primal_cut_rank (by intro r h; contradiction) hl hr] at rank
      exact combine_independent_correct hl hr rank (il hl) (ir hr)
    next _ => exact quotient_solve_correct hf triple

end PvsNP.CNF.Affine.Fourier
