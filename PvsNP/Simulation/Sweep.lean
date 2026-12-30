import PvsNP.Simulation.Stacks

/-!
Serialize parallel stack updates on one tape. A marked column stores one
depth across every stack. Blank data in a marked column are distinct from
a blank tape cell. At age n the tape has exactly n marked columns.
-/
set_option autoImplicit false
namespace PvsNP.Simulation.Stacks.Sweep
open Cells
variable {Q R : Type}

abbrev Cell (R : Type) := Option (Row R)
abbrev Task (Q R : Type) := Q × Plan R × Cell R
abbrev Phase (Q R : Type) := Q ⊕ Task Q R ⊕ (Task Q R × Row R) ⊕
    (Task Q R × Row R × Row R) ⊕ Q

def ready (q : Q) : Phase Q R := .inl q
def go (q : Q) (p : Plan R) (u : Cell R) : Phase Q R := .inr (.inl (q,p,u))
def look (t : Task Q R) (r : Row R) : Phase Q R := .inr (.inr (.inl (t,r)))
def put (t : Task Q R) (r v : Row R) : Phase Q R := .inr (.inr (.inr (.inl (t,r,v))))
def back (q : Q) : Phase Q R := .inr (.inr (.inr (.inr q)))

def table (m : Program Q R) : Table (Phase Q R) (Cell R)
  | .inl q, a, z =>
    match m.table q a (z.getD (blanks R)) with
    | .inl b => .inl b
    | .inr (s,i,p) => .inr (go s p none,z,i,.stay)
  | .inr (.inl (q,p,u)), _, none =>
    .inr (back q, some (localRow p u (blanks R) (blanks R)), .stay,.stay)
  | .inr (.inl t), _, some r => .inr (look t r, some r,.stay,.right)
  | .inr (.inr (.inl (t,r))), _, z => .inr (put t r (z.getD (blanks R)), z,.stay,.left)
  | .inr (.inr (.inr (.inl ((q,p,u),r,v)))), _, _ =>
    .inr (go q p (some r), some (localRow p u r v),.stay,.right)
  | .inr (.inr (.inr (.inr q))), _, none => .inr (ready q,none,.stay,.right)
  | .inr (.inr (.inr (.inr q))), _, some r => .inr (back q,some r,.stay,.left)

def machine (m : Program Q R) : Wide (Phase Q R) (Cell R) :=
  ⟨ready m.start, none, table m⟩

def past (s : Store R) : Nat → Cells (Cell R)
  | 0 => fun _ => none
  | d+1 => push (some (row s d)) (past s d)

def future (s : Store R) (d : Nat) : Nat → Cells (Cell R)
  | 0 => fun _ => none
  | k+1 => push (some (row s d)) (future s (d+1) k)

theorem read_future (s : Store R) (d k : Nat) (h : Fits s (d+k)) :
    (future s d k 0).getD (blanks R) = row s d := by
  cases k with
  | zero => exact (h d (by omega)).symm
  | succ => rfl

theorem rewind (m : Program Q R) (x : Bits) (n : Nat) (q : Q) (i : Int)
    (s : Store R) (d k : Nat) :
    (machine m).run x (n + d + 2) ⟨back q,i,past s d,future s d (k+1)⟩ =
      (machine m).run x n ⟨ready q,i,past s 0,future s 0 (d+k+1)⟩ := by
  induction d generalizing k with
  | zero =>
    rw [Nat.zero_add, Wide.run]
    simp only [back, machine, future, top_push, table, Point.next, pop_push, Move.apply]
    rw [Wide.run]
    have e : push (none : Cell R) (past s 0) = past s 0 := push_pop (past s 0)
    simp only [past, pop, table, Point.next, Move.apply, pop_push]
    exact congrArg (fun a => (machine m).run x n ⟨ready q,i,a,future s 0 (k+1)⟩) e
  | succ d ih =>
    rw [show n+(d+1)+2 = n+d+2+1 by omega, Wide.run]
    rw [show d+1+k+1 = d+(k+1)+1 by omega]
    exact ih (k+1)

/-- Each old column takes three table queries. Reading one column ahead
    provides the dropped-stack data. The first unmarked cell gets the new
    last row, including any data pushed from the previous column. -/
theorem advance (m : Program Q R) (x : Bits) (n : Nat) (q : Q) (i : Int)
    (p : Plan R) (s : Store R) (d k : Nat) (h : Fits s (d+k)) :
    (machine m).run x (n+3*k+1)
      ⟨go q p (prev s d),i,past (update p s) d,future s d k⟩ =
    (machine m).run x n
      ⟨back q,i,past (update p s) (d+k),future (update p s) (d+k) 1⟩ := by
  induction k generalizing d with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,Wide.run]
    have e := local_correct p s d
    rw [h d (by omega),h (d+1) (by omega)] at e
    simp only [machine, go, table, future, Point.next, Move.apply, e]
    rfl
  | succ k ih =>
    have h' : Fits s (d+1+k) := by rw [show d+1+k = d+(k+1) by omega]; exact h
    have e := read_future s (d+1) k h'
    rw [show n+3*(k+1)+1 = n+3*k+1+1+1+1 by omega, Wide.run]
    simp only [machine, go, table, future, top_push, Point.next, Move.apply, pop_push]
    rw [Wide.run]
    simp only [look, table, Point.next, Move.apply, top_push, pop_push, push_pop, e]
    rw [Wide.run]
    simp only [put, table, Point.next, Move.apply, pop_push, local_correct]
    rw [show d+(k+1) = d+1+k by omega]
    exact ih (d+1) h'

/-- Starting at age a the next simulated step costs 4a+4 queries.
    The closed form at the initial age is 2n(n+1). -/
def budget (a n : Nat) := n*(4*a+2*n+2)

theorem budget_succ (a n : Nat) :
    budget a (n+1) = budget (a+1) n + a + 2 + 3*a + 1 + 1 := by
  simp only [budget,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  omega

theorem correct (m : Program Q R) (x : Bits) (n : Nat) (q : Q) (i : Int)
    (s : Store R) (a : Nat) (h : Fits s a) :
    (machine m).run x (budget a n) ⟨ready q,i,past s 0,future s 0 a⟩ =
      m.run x n q i s := by
  induction n generalizing q i s a with
  | zero => rw [budget,Nat.zero_mul]; rfl
  | succ n ih =>
    have h₀ : Fits s (0+a) := by rw [Nat.zero_add]; exact h
    rw [budget_succ,Wide.run,Program.run]
    simp only [machine, ready, table, read_future _ _ _ h₀]
    cases m.table q (load x i) (row s 0) with
    | inl => rfl
    | inr t =>
      obtain ⟨u,d,p⟩ := t
      simp only [Point.next,push_pop]
      have forward := advance m x (budget (a+1) n + a + 2) u (d.apply i) p s 0 a h₀
      rw [Nat.zero_add] at forward
      exact forward.trans ((rewind m x (budget (a+1) n) u (d.apply i)
        (update p s) a 0).trans (ih u (d.apply i) _ _ (h.update p)))

theorem eval (m : Program Q R) (x : Bits) (n : Nat) :
    (machine m).eval x (n*(2*n+2)) = m.eval x n := by
  have e := correct m x n m.start 0 (zero R) 0 (zero_fits R)
  rw [budget,Nat.mul_zero,Nat.zero_add] at e
  exact e

end PvsNP.Simulation.Stacks.Sweep

namespace PvsNP.Simulation.Stacks

/-- A single original machine with quadratic overhead for any fixed
    finite control and finite family of parallel stacks. -/
theorem Program.realize {Q R : Type} [Listed Q] [Listed R] (m : Program Q R) :
    ∃ (t : Machine) (k : Nat), 0 < k ∧ ∀ (x w : Bits) (n : Nat),
      t.eval x w (k*(n*(2*n+2))) = m.eval x n := by
  obtain ⟨t,k,hk,h⟩ := (Sweep.machine m).realize
  exact ⟨t,k,hk,fun x w n => (h _ _ _).trans (Sweep.eval m x n)⟩

end PvsNP.Simulation.Stacks
