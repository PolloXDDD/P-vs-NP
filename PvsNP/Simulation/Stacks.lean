import PvsNP.Simulation.Alphabet

/-!
A fixed finite family of stacks. Each update reads the old store, so
whole stacks may be copied in parallel. The following sweep simulation
accounts for the physical cost of these assignments.
-/
set_option autoImplicit false
namespace PvsNP.Simulation

namespace Stacks
open Cells
variable {R Q : Type}

abbrev Word := Cells Symbol
abbrev Store (R : Type) := R → Word
abbrev Row (R : Type) := R → Symbol

def empty : Word := fun _ => none
def zero (R : Type) : Store R := fun _ => empty
def blanks (R : Type) : Row R := fun _ => none
def row (s : Store R) (d : Nat) : Row R := fun r => s r d

inductive Op (R : Type) where
  | clear
  | copy (i : R)
  | cons (b : Symbol) (i : R)
  | drop (i : R)

instance [Listed R] : Listed (Op R) := by
  let unpack : Unit ⊕ R ⊕ (Symbol × R) ⊕ R → Op R
    | .inl _ => .clear
    | .inr (.inl i) => .copy i
    | .inr (.inr (.inl (b,i))) => .cons b i
    | .inr (.inr (.inr i)) => .drop i
  apply Listed.of_map unpack
  intro y
  cases y with
  | clear => exact ⟨.inl (),rfl⟩
  | copy i => exact ⟨.inr (.inl i),rfl⟩
  | cons b i => exact ⟨.inr (.inr (.inl (b,i))),rfl⟩
  | drop i => exact ⟨.inr (.inr (.inr i)),rfl⟩

abbrev Plan (R : Type) := R → Op R

def Op.eval (s : Store R) : Op R → Word
  | .clear => empty
  | .copy i => s i
  | .cons b i => push b (s i)
  | .drop i => pop (s i)

def update (p : Plan R) (s : Store R) : Store R := fun i => (p i).eval s

def prev (s : Store R) : Nat → Option (Row R)
  | 0 => none
  | d+1 => some (row s d)

def localRow (p : Plan R) (before : Option (Row R)) (now after : Row R) : Row R := fun i =>
  match p i with
  | .clear => none
  | .copy j => now j
  | .cons b j => match before with
    | none => b
    | some r => r j
  | .drop j => after j

theorem local_correct (p : Plan R) (s : Store R) (d : Nat) :
    localRow p (prev s d) (row s d) (row s (d+1)) = row (update p s) d := by
  funext i
  unfold localRow row update
  cases p i <;> cases d <;> rfl

/-- A bound on the support, even for stacks containing internal blanks. -/
def Fits (s : Store R) (n : Nat) : Prop := ∀ d, n ≤ d → row s d = blanks R

theorem zero_fits (R : Type) : Fits (zero R) 0 := fun _ _ => rfl

theorem Fits.update {s : Store R} {n : Nat} (h : Fits s n) (p : Plan R) :
    Fits (Stacks.update p s) (n+1) := by
  intro d hd
  cases d with
  | zero => omega
  | succ d =>
    rw [← local_correct,prev,h d (by omega),h (d+1) (by omega),h (d+1+1) (by omega)]
    funext i
    unfold localRow
    cases p i <;> rfl

structure Program (Q R : Type) where
  start : Q
  table : Q → Symbol → Row R → Bool ⊕ Q × Move × Plan R

namespace Program

def run (m : Program Q R) (x : Bits) : Nat → Q → Int → Store R → Option Bool
  | 0, _, _, _ => none
  | n+1,q,i,s =>
    match m.table q (load x i) (row s 0) with
    | .inl b => some b
    | .inr (u,d,p) => m.run x n u (d.apply i) (update p s)

def eval (m : Program Q R) (x : Bits) (n : Nat) : Option Bool :=
  m.run x n m.start 0 (zero R)

theorem mono (m : Program Q R) (x : Bits) {n t : Nat} (h : n ≤ t)
    (q : Q) (i : Int) (s : Store R) {b : Bool} (r : m.run x n q i s = some b) :
    m.run x t q i s = some b := by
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
end Stacks
end PvsNP.Simulation
