import PvsNP.Simulation.Alphabet
import PvsNP.Simulation.ReadTwo.Pairs

/-! Finite alphabet coding with the actual input and certificate
heads retained through every layer. Reuse the blank-preserving
Block encoding. -/
set_option autoImplicit false
namespace PvsNP.Simulation.ReadTwo
open PvsNP.Simulation.Block (fill mark read mark_blank read_mark)

theorem realizeBlocks (n : Nat) {Q : Type} [Listed Q] (m : Wide Q (Block n))
    (blank : m.blank = fill none n) :
    ∃ t : Machine, ∀ (x w : Bits) (fuel : Nat),
      t.eval x w (4^n*fuel) = m.eval x w fuel := by
  induction n generalizing Q with
  | zero =>
    let u : Wide Q Symbol := m
    refine ⟨u.binary, fun x w f => ?_⟩
    rw [Nat.pow_zero,Nat.one_mul]
    exact Wide.binary_eval u blank x w f
  | succ n ih =>
    let u : Wide Q (Block n × Block n) := m
    have h : u.blank = (fill none n, fill none n) := blank
    have hz : u.halve.blank = fill none n := congrArg Prod.fst h
    obtain ⟨t, ht⟩ := ih u.halve hz
    refine ⟨t,fun x w f => ?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,ht]
    exact Wide.halve_eval u _ h x w f


/-- A single machine and a single constant work for all inputs, certificate
    tapes, and budgets, including the exhausted-budget result. -/
theorem Wide.realize {Q A : Type} [Listed Q] [Listed A] (m : Wide Q A) :
    ∃ (t : Machine) (k : Nat), 0 < k ∧ ∀ (x w : Bits) (fuel : Nat),
      t.eval x w (k*fuel) = m.eval x w fuel := by
  classical
  let xs := Listed.all A
  let enc (a : A) := Block.mark m.blank a xs
  let dec := Block.read m.blank xs
  have inv (a : A) : dec (enc a) = a := Block.read_mark _ _ _ (.inl (Listed.covers a))
  obtain ⟨t,h⟩ := realizeBlocks xs.length (m.recode enc dec) (Block.mark_blank m.blank xs)
  refine ⟨t,4^xs.length,Nat.pow_pos (by decide),fun x w n => ?_⟩
  rw [h]
  exact m.recode_run enc dec inv x w n m.init

end PvsNP.Simulation.ReadTwo
