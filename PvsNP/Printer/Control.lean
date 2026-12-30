import PvsNP.Printer.Code

/-!
Compile structured control into a finite set of labels. An exit label
serves as the continuation. A loop back-edge uses the test label again,
so repeating a block never allocates any additional control states.
-/
set_option autoImplicit false
namespace PvsNP.Printer
open Simulation Simulation.Stacks
variable {Q : Type} {n : Nat}

namespace Code

def Label : Code → Type
  | .assign _ _ => Unit
  | .seq u v => u.Label ⊕ v.Label
  | .test _ _ u v => Option (u.Label ⊕ v.Label)
  | .loop _ u => Option u.Label

instance (c : Code) : Listed c.Label := by
  induction c with
  | assign => exact inferInstanceAs (Listed Unit)
  | seq u v _ _ => exact inferInstanceAs (Listed (u.Label ⊕ v.Label))
  | test _ _ u v _ _ => exact inferInstanceAs (Listed (Option (u.Label ⊕ v.Label)))
  | loop _ u _ => exact inferInstanceAs (Listed (Option u.Label))

def entry : (c : Code) → c.Label
  | .assign _ _ => ()
  | .seq u _ => .inl u.entry
  | .test _ _ _ _ => none
  | .loop _ _ => none

def dispatch (c : Code) (f : c.Label → Q) (exit : Q) (l : c.Label)
    (r : Row (Reg n)) : Q × Plan (Reg n) :=
  match c with
  | .assign i a => (exit,writePlan i a r)
  | .seq u v =>
    match l with
    | .inl p => u.dispatch (fun q => f (.inl q)) (f (.inr v.entry)) p r
    | .inr p => v.dispatch (fun q => f (.inr q)) exit p r
  | .test i z u v =>
    match l with
    | none => (if r (index n i) = z then f (some (.inl u.entry)) else f (some (.inr v.entry)),
               Op.copy)
    | some (.inl p) => u.dispatch (fun q => f (some (.inl q))) exit p r
    | some (.inr p) => v.dispatch (fun q => f (some (.inr q))) exit p r
  | .loop i u =>
    match l with
    | none => (if r (index n i) = none then exit else f (some u.entry),Op.copy)
    | some p => u.dispatch (fun q => f (some q)) (f none) p r

def Inside (c : Code) (m : Program Q (Reg n)) (f : c.Label → Q) (exit : Q) : Prop :=
  ∀ q a r, m.table (f q) a r =
    .inr ((c.dispatch f exit q r).1,.stay,(c.dispatch f exit q r).2)

end Code

theorem copy_update {R : Type} (s : Store R) : update Op.copy s = s := rfl

/-- A verified source execution takes at most its source cost in the
    compiled table, whatever computation follows the exit label. -/
theorem Runs.compile {c : Code} {s t : Mem} {cost : Nat} (h : Runs c s t cost)
    (bound : c.high ≤ n) (m : Program Q (Reg n)) (f : c.Label → Q) (exit : Q)
    (impl : c.Inside m f exit) (x : Bits) (ip : Int) (k : Nat) (v : Store (Reg n))
    (after : m.finish x k exit ip (encode n t) = some v) :
    m.finish x (cost+k) (f c.entry) ip (encode n s) = some v := by
  induction h generalizing exit k with
  | assign i a s =>
    rw [Nat.one_add,Program.finish,impl]
    simp only [Code.dispatch,Move.apply,write_correct s i a
      (show a.high ≤ n from Nat.le_trans (Nat.le_max_right _ _) bound)]
    exact after
  | @seq u w s t r a b _ _ ih₁ ih₂ =>
    rw [Nat.add_assoc]
    have bu : u.high ≤ n := Nat.le_trans (Nat.le_max_left _ _) bound
    have bw : w.high ≤ n := Nat.le_trans (Nat.le_max_right _ _) bound
    have right := ih₂ bw (fun q => f (.inr q)) exit
      (fun q a r => impl (.inr q) a r) k after
    exact ih₁ bu (fun q => f (.inl q)) (f (.inr w.entry))
      (fun q a r => impl (.inl q) a r) (b+k) right
  | @yes i z u w s t a eq _ ih =>
    simp only [Code.high,Nat.max_le] at bound
    rw [Nat.succ_add,Program.finish,impl]
    simp only [Code.entry,Code.dispatch,read s bound.1,eq,ite_true,Move.apply,copy_update]
    exact ih bound.2.1 (fun q => f (some (.inl q))) exit
      (fun q a r => impl (some (.inl q)) a r) k after
  | @no i z u w s t a neq _ ih =>
    simp only [Code.high,Nat.max_le] at bound
    rw [Nat.succ_add,Program.finish,impl]
    simp only [Code.entry,Code.dispatch,read s bound.1,neq,ite_false,Move.apply,copy_update]
    exact ih bound.2.2 (fun q => f (some (.inr q))) exit
      (fun q a r => impl (some (.inr q)) a r) k after
  | @done i u s eq =>
    simp only [Code.high,Nat.max_le] at bound
    rw [Nat.one_add,Program.finish,impl]
    simp only [Code.entry,Code.dispatch,read s bound.1,eq,List.head?_nil,ite_true,
      Move.apply,copy_update]
    exact after
  | @more i u s t r a b neq _ _ ih₁ ih₂ =>
    have tail := ih₂ bound f exit impl k after
    simp only [Code.high,Nat.max_le] at bound
    have ne : (s i).head? ≠ none := by simpa using neq
    rw [Nat.succ_add,Nat.add_assoc,Program.finish,impl]
    simp only [Code.entry,Code.dispatch,read s bound.1,ne,ite_false,Move.apply,copy_update]
    exact ih₁ bound.2 (fun q => f (some q)) (f none)
      (fun q a r => impl (some q) a r) (b+k) tail
  | weaken _ le ih =>
    exact m.finish_mono _ (Nat.add_le_add_right le k) _ _ _ (ih bound f exit impl k after)

end PvsNP.Printer
