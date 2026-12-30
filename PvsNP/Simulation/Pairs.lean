import PvsNP.Simulation.Wide

/-!
Replace each pair by two adjacent cells. The second query can halt.
An ordinary step reads both components, writes the second then the first,
and moves one extra half-block. This costs four queries in total.
-/
set_option autoImplicit false
namespace PvsNP.Simulation.Wide
open Cells

variable {Q A : Type}

/-- Adjacent pairs in the order seen from the current head. -/
def weave (s : Cells (A × A)) : Cells A
  | 0 => (s 0).1
  | 1 => (s 0).2
  | i+2 => weave (pop s) i

theorem weave_pair (s : Cells (A × A)) :
    weave s = push (s 0).1 (push (s 0).2 (weave (pop s))) := by
  funext n
  match n with
  | 0 | 1 | _ + 2 => rfl

theorem weave_push (a : A × A) (s : Cells (A × A)) :
    weave (push a s) = push a.1 (push a.2 (weave s)) := by
  rw [weave_pair]; rfl

theorem weave_const (a : A) : weave (fun _ => (a,a)) = fun _ => a := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | i + 2 => exact ih i (by omega)

/-- Read the left half, read the right half, finish writing, finish moving. -/
abbrev Phase (Q A : Type) := Q ⊕ (Q × A) ⊕ (Q × A × Move) ⊕ (Q × Move)

def splitPoint (c : Point Q (A × A)) : Point (Phase Q A) A :=
  ⟨.inl c.state, c.pos, weave (Prod.swap ∘ c.left), weave c.right⟩

def splitTable (m : Wide Q (A × A)) : Table (Phase Q A) A
  | .inl q, _, u => .inr (.inr (.inl (q,u)), u, .stay, .right)
  | .inr (.inl (q,u)), x, v =>
    match m.table q x (u,v) with
    | .inl b => .inl b
    | .inr (s,(a,b),i,d) => .inr (.inr (.inr (.inl (s,a,d))), b, i, .left)
  | .inr (.inr (.inl (s,a,d))), _, _ => .inr (.inr (.inr (.inr (s,d))), a, .stay, d)
  | .inr (.inr (.inr (s,d))), _, a => .inr (.inl s, a, .stay, d)

def halve (m : Wide Q (A × A)) : Wide (Phase Q A) A :=
  ⟨.inl m.start, m.blank.1, splitTable m⟩

private theorem readPair (m : Wide Q (A × A)) (x : Bits) (n : Nat)
    (c : Point Q (A × A)) :
    m.halve.run x (n+2) (splitPoint c) =
      match m.table c.state (load x c.pos) (c.right 0) with
      | .inl b => some b
      | .inr (s,(a,b),i,d) =>
        m.halve.run x n ⟨.inr (.inr (.inl (s,a,d))), i.apply c.pos,
          weave (Prod.swap ∘ c.left),
          push (c.right 0).1 (push b (weave (pop c.right)))⟩ := by
  unfold splitPoint
  rw [weave_pair c.right, run]
  simp only [halve, splitTable, top_push, Point.next, Move.apply, pop_push]
  rw [run]
  simp only [splitTable, top_push]
  cases m.table c.state (load x c.pos) (c.right 0) <;> rfl

private theorem writePair (m : Wide Q (A × A)) (x : Bits) (n : Nat)
    (c : Point Q (A × A)) (s : Q) (a b : A) (i d : Move) :
    m.halve.run x (n+2) ⟨.inr (.inr (.inl (s,a,d))), i.apply c.pos,
          weave (Prod.swap ∘ c.left),
          push (c.right 0).1 (push b (weave (pop c.right)))⟩ =
      m.halve.run x n (splitPoint (c.next s (a,b) i d)) := by
  cases d <;> rw [run] <;>
    simp only [halve,splitTable,Point.next,Move.apply,pop_push,top_push,splitPoint,
      map_push,weave_push] <;> rw [run] <;>
    simp only [splitTable,Point.next,Move.apply,pop_push,top_push]
  · rw [weave_pair (Prod.swap ∘ c.left)]
    rfl
  · rfl

theorem halve_run (m : Wide Q (A × A)) (x : Bits) (n : Nat) (c : Point Q (A × A)) :
    m.halve.run x (4*n) (splitPoint c) = m.run x n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    conv => rhs; rw [run]
    rw [Nat.mul_succ, show 4*n+4 = 4*n+2+2 by omega, readPair]
    cases m.table c.state (load x c.pos) (c.right 0) with
    | inl => rfl
    | inr p =>
      obtain ⟨s,⟨a,b⟩,i,d⟩ := p
      exact (writePair m x (4*n) c s a b i d).trans (ih _)

theorem halve_eval (m : Wide Q (A × A)) (z : A) (h : m.blank = (z,z))
    (x : Bits) (n : Nat) : m.halve.eval x (4*n) = m.eval x n := by
  have e : m.halve.init = splitPoint m.init := by
    unfold init halve splitPoint
    simp only [h, Function.comp_def, Prod.swap, weave_const]
  unfold eval
  rw [e, halve_run]

end PvsNP.Simulation.Wide
