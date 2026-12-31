import PvsNP.AffineFourierDual

/-! Count trial triples separately from Gaussian operations inside a
trial. The search stops at the first verified contraction. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Triple

def thirdCost (n : Nat) (s t : Space) : Events → Nat
  | [] => 0
  | u::us => 1+if (merge n s t u).isSome then 0 else thirdCost n s t us

theorem third_cost_bound (n : Nat) (s t : Space) (es : Events) :
    thirdCost n s t es≤es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    rw [thirdCost]
    split <;> simp <;> omega

def secondCost (n : Nat) (s : Space) : Events → Nat
  | [] => 0
  | t::ts => thirdCost n s t ts+
    if (pullThird n s t ts).isSome then 0 else secondCost n s ts

theorem second_cost_bound (n : Nat) (s : Space) (es : Events) :
    secondCost n s es≤es.length^2 := by
  induction es with
  | nil => simp [secondCost]
  | cons t ts ih =>
    have h := third_cost_bound n s t ts
    rw [secondCost,List.length_cons,Nat.pow_succ,Nat.pow_one]
    split
    · simp only [Nat.add_zero]
      exact Nat.le_trans h (by
        have le := Nat.mul_le_mul_left (ts.length+1) (show 1≤ts.length+1 by omega)
        omega)
    · calc
        _≤ts.length+ts.length^2 := Nat.add_le_add h ih
        _≤(ts.length+1)*(ts.length+1) := by
          rw [Nat.pow_succ,Nat.pow_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
          omega

def onceCost (n : Nat) : Events → Nat
  | [] => 0
  | s::es => secondCost n s es+
    if (pullSecond n s es).isSome then 0 else onceCost n es

theorem once_cost_bound (n : Nat) (es : Events) :
    onceCost n es≤es.length^3 := by
  induction es with
  | nil => simp [onceCost]
  | cons s es ih =>
    have h := second_cost_bound n s es
    have e : (es.length+1)^3=es.length^3+3*es.length^2+3*es.length+1 := by
      rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
      simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one]
      omega
    rw [onceCost,List.length_cons,e]
    split <;> omega

def loopCost (n : Nat) : Nat → Events → Nat
  | 0,_ => 0
  | fuel+1,es =>
    match Union.once n es with
    | some out => loopCost n fuel out
    | none => onceCost n es + match once n es with
      | some out => loopCost n fuel out
      | none => 0

theorem loop_cost_bound {n : Nat} (fuel : Nat) {es : Events} (he : Valid n es) :
    loopCost n fuel es≤fuel*es.length^3 := by
  induction fuel generalizing es with
  | zero => simp [loopCost]
  | succ fuel ih =>
    rw [loopCost]
    cases e : Union.once n es with
    | some out =>
      obtain ⟨hv,len,_⟩ := Union.once_info he e
      have le := Nat.mul_le_mul_left fuel (Nat.pow_le_pow_left (show out.length≤es.length by omega) 3)
      have b := Nat.le_trans (ih hv) le
      change loopCost n fuel out≤_
      rw [Nat.add_mul,Nat.one_mul]
      omega
    | none =>
      have b := once_cost_bound n es
      cases et : once n es with
      | none =>
        simp only [Nat.add_zero]
        rw [Nat.add_mul,Nat.one_mul]
        omega
      | some out =>
        obtain ⟨hv,len,_⟩ := once_info he et
        have le := Nat.mul_le_mul_left fuel (Nat.pow_le_pow_left (show out.length≤es.length by omega) 3)
        have q := Nat.le_trans (ih hv) le
        change onceCost n es+loopCost n fuel out≤_
        rw [Nat.add_mul,Nat.one_mul]
        omega

end PvsNP.CNF.Affine.Union.Triple
