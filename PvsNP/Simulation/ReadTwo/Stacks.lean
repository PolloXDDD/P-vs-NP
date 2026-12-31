import PvsNP.Simulation.Stacks
import PvsNP.Simulation.ReadTwo.Alphabet

/-! Parallel stack programs reading two independently moving
read-only heads. The store and update algebra are unchanged. -/
set_option autoImplicit false
namespace PvsNP.Simulation.ReadTwo.Stacks
open PvsNP.Simulation.Stacks (Store Row Plan row update zero)
variable {Q R : Type}

structure Program (Q R : Type) where
  start : Q
  table : Q → ReadPair → Row R → Bool ⊕ Q × InputMove × Plan R

namespace Program

def run (m : Program Q R) (x w : Bits) : Nat → Q → InputPos → Store R → Option Bool
  | 0, _, _, _ => none
  | n+1,q,i,s =>
    match m.table q (readInput x w i) (row s 0) with
    | .inl b => some b
    | .inr (u,d,p) => m.run x w n u (moveInput d i) (update p s)

def eval (m : Program Q R) (x w : Bits) (n : Nat) : Option Bool :=
  m.run x w n m.start (0,0) (zero R)

theorem mono (m : Program Q R) (x w : Bits) {n t : Nat} (h : n ≤ t)
    (q : Q) (i : InputPos) (s : Store R) {b : Bool} (r : m.run x w n q i s = some b) :
    m.run x w t q i s = some b := by
  induction n generalizing t q i s with
  | zero => simp [run] at r
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [run] at r ⊢
      split at r
      · exact r
      · exact ih (Nat.le_of_succ_le_succ h) _ _ _ r

end Program
end PvsNP.Simulation.ReadTwo.Stacks
