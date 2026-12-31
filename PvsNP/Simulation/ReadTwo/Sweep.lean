import PvsNP.Simulation.Sweep
import PvsNP.Simulation.ReadTwo.Stacks

/-! Sweep the same stack rows as before, preserving both actual
read-only heads. The source dispatch moves them once, and every
physical sweep microstep leaves them fixed. -/
set_option autoImplicit false
namespace PvsNP.Simulation.ReadTwo.Stacks.Sweep
open Cells
open PvsNP.Simulation.Stacks (Store Row Plan row update zero blanks prev localRow local_correct Fits zero_fits)
open PvsNP.Simulation.Stacks.Sweep (Cell Task Phase ready go look put back past future read_future budget budget_succ)
variable {Q R : Type}

def table (m : Program Q R) : Table (Phase Q R) (Cell R)
  | .inl q, a, z =>
    match m.table q a (z.getD (blanks R)) with
    | .inl b => .inl b
    | .inr (s,i,p) => .inr (go s p none,z,i,.stay)
  | .inr (.inl (q,p,u)), _, none =>
    .inr (back q, some (localRow p u (blanks R) (blanks R)), stayInput,.stay)
  | .inr (.inl t), _, some r => .inr (look t r, some r,stayInput,.right)
  | .inr (.inr (.inl (t,r))), _, z => .inr (put t r (z.getD (blanks R)), z,stayInput,.left)
  | .inr (.inr (.inr (.inl ((q,p,u),r,v)))), _, _ =>
    .inr (go q p (some r), some (localRow p u r v),stayInput,.right)
  | .inr (.inr (.inr (.inr q))), _, none => .inr (ready q,none,stayInput,.right)
  | .inr (.inr (.inr (.inr q))), _, some r => .inr (back q,some r,stayInput,.left)

def machine (m : Program Q R) : Wide (Phase Q R) (Cell R) :=
  ⟨ready m.start, none, table m⟩

theorem rewind (m : Program Q R) (x w : Bits) (n : Nat) (q : Q) (i : InputPos)
    (s : Store R) (d k : Nat) :
    (machine m).run x w (n + d + 2) ⟨back q,i,past s d,future s d (k+1)⟩ =
      (machine m).run x w n ⟨ready q,i,past s 0,future s 0 (d+k+1)⟩ := by
  induction d generalizing k with
  | zero =>
    rw [Nat.zero_add, Wide.run]
    simp only [back, machine, future, top_push, table, Point.next, pop_push, stay_input]
    rw [Wide.run]
    have e : push (none : Cell R) (past s 0) = past s 0 := push_pop (past s 0)
    simp only [past, pop, table, Point.next, pop_push]
    exact congrArg (fun a => (machine m).run x w n ⟨ready q,i,a,future s 0 (k+1)⟩) e
  | succ d ih =>
    rw [show n+(d+1)+2 = n+d+2+1 by omega, Wide.run]
    rw [show d+1+k+1 = d+(k+1)+1 by omega]
    exact ih (k+1)

/-- Each old column takes three table queries. Reading one column ahead
    provides the dropped-stack data. The first unmarked cell gets the new
    last row, including any data pushed from the previous column. -/
theorem advance (m : Program Q R) (x w : Bits) (n : Nat) (q : Q) (i : InputPos)
    (p : Plan R) (s : Store R) (d k : Nat) (h : Fits s (d+k)) :
    (machine m).run x w (n+3*k+1)
      ⟨go q p (prev s d),i,past (update p s) d,future s d k⟩ =
    (machine m).run x w n
      ⟨back q,i,past (update p s) (d+k),future (update p s) (d+k) 1⟩ := by
  induction k generalizing d with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,Wide.run]
    have e := local_correct p s d
    rw [h d (by omega),h (d+1) (by omega)] at e
    simp only [machine, go, table, future, Point.next, stay_input, e]
    rfl
  | succ k ih =>
    have h' : Fits s (d+1+k) := by rw [show d+1+k = d+(k+1) by omega]; exact h
    have e := read_future s (d+1) k h'
    rw [show n+3*(k+1)+1 = n+3*k+1+1+1+1 by omega, Wide.run]
    simp only [machine, go, table, future, top_push, Point.next, stay_input, pop_push]
    rw [Wide.run]
    simp only [look, table, Point.next, stay_input, top_push, pop_push, push_pop, e]
    rw [Wide.run]
    simp only [put, table, Point.next, stay_input, pop_push, local_correct]
    rw [show d+(k+1) = d+1+k by omega]
    exact ih (d+1) h'

theorem correct (m : Program Q R) (x w : Bits) (n : Nat) (q : Q) (i : InputPos)
    (s : Store R) (a : Nat) (h : Fits s a) :
    (machine m).run x w (budget a n) ⟨ready q,i,past s 0,future s 0 a⟩ =
      m.run x w n q i s := by
  induction n generalizing q i s a with
  | zero => rw [budget,Nat.zero_mul]; rfl
  | succ n ih =>
    have h₀ : Fits s (0+a) := by rw [Nat.zero_add]; exact h
    rw [budget_succ,Wide.run,Program.run]
    simp only [machine, ready, table, read_future _ _ _ h₀]
    cases m.table q (readInput x w i) (row s 0) with
    | inl => rfl
    | inr t =>
      obtain ⟨u,d,p⟩ := t
      simp only [Point.next,push_pop]
      have forward := advance m x w (budget (a+1) n + a + 2) u (moveInput d i) p s 0 a h₀
      rw [Nat.zero_add] at forward
      exact forward.trans ((rewind m x w (budget (a+1) n) u (moveInput d i)
        (update p s) a 0).trans (ih u (moveInput d i) _ _ (h.update p)))

theorem eval (m : Program Q R) (x w : Bits) (n : Nat) :
    (machine m).eval x w (n*(2*n+2)) = m.eval x w n := by
  have e := correct m x w n m.start (0,0) (zero R) 0 (zero_fits R)
  rw [budget,Nat.mul_zero,Nat.zero_add] at e
  exact e

end PvsNP.Simulation.ReadTwo.Stacks.Sweep

namespace PvsNP.Simulation.ReadTwo.Stacks

/-- A single original machine with quadratic overhead for any fixed
    finite control and finite family of parallel stacks. -/
theorem Program.realize {Q R : Type} [Listed Q] [Listed R] (m : Program Q R) :
    ∃ (t : Machine) (k : Nat), 0 < k ∧ ∀ (x w : Bits) (n : Nat),
      t.eval x w (k*(n*(2*n+2))) = m.eval x w n := by
  obtain ⟨t,k,hk,h⟩ := (Sweep.machine m).realize
  exact ⟨t,k,hk,fun x w n => (h _ _ _).trans (Sweep.eval m x w n)⟩

end PvsNP.Simulation.ReadTwo.Stacks
