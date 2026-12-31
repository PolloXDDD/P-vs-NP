import PvsNP.Classes

/-! A fixed finite number of two-way binary-plus-blank work tapes.
The input and certificate are independent read-only tapes. Each
query observes every current cell, and one step updates all work
tapes and head positions simultaneously. The finite tape count is
chosen with the machine, never as a function of input length. -/
set_option autoImplicit false
namespace PvsNP

inductive MultiAction (q r : Nat) where
  | halt (answer : Bool)
  | step (state : Fin q) (write : Fin r → Symbol)
      (input cert : Move) (work : Fin r → Move)

structure MultiMachine (r : Nat) where
  q : Nat
  start : Fin q
  transition : Fin q → Symbol → Symbol → (Fin r → Symbol) → MultiAction q r

structure MultiConfig (q r : Nat) where
  state : Fin q
  input : Int := 0
  cert : Int := 0
  head : Fin r → Int := fun _ => 0
  work : Fin r → Tape := fun _ _ => none

def MultiConfig.read {q r : Nat} (c : MultiConfig q r) : Fin r → Symbol :=
  fun j => c.work j (c.head j)

def MultiConfig.advance {q r : Nat} (c : MultiConfig q r) (s : Fin q)
    (b : Fin r → Symbol) (i j : Move) (d : Fin r → Move) : MultiConfig q r :=
  ⟨s,i.apply c.input,j.apply c.cert,fun h => (d h).apply (c.head h),
    fun h z => if z=c.head h then b h else c.work h z⟩

namespace MultiMachine
variable {r : Nat}

def run (m : MultiMachine r) (x w : Bits) : Nat → MultiConfig m.q r → Option Bool
  | 0,_ => none
  | n+1,c =>
    match m.transition c.state (load x c.input) (load w c.cert) c.read with
    | .halt b => some b
    | .step s b i j d => run m x w n (c.advance s b i j d)

def eval (m : MultiMachine r) (x w : Bits) (fuel : Nat) : Option Bool :=
  m.run x w fuel {state := m.start}

theorem run_mono (m : MultiMachine r) (x w : Bits) {n t : Nat} (h : n≤t)
    (c : MultiConfig m.q r) (b : Bool) (e : m.run x w n c=some b) :
    m.run x w t c=some b := by
  induction n generalizing t c with
  | zero => simp [run] at e
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [run] at e ⊢
      split at e
      · exact e
      · exact ih (Nat.le_of_succ_le_succ h) _ e

def blind (m : MultiMachine r) : MultiMachine r :=
  {m with transition := fun s a _ b => m.transition s a none b}

theorem blind_run (m : MultiMachine r) (x w : Bits) (n : Nat) (c : MultiConfig m.q r) :
    m.blind.run x w n c=m.run x [] n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have blank : load [] c.cert=none := by simp [load]
    simp only [run,blank,blind]
    simp only [blind] at ih ⊢
    split <;> first | rfl | apply ih

theorem blind_eval (m : MultiMachine r) (x w : Bits) (n : Nat) :
    m.blind.eval x w n=m.eval x [] n :=
  m.blind_run x w n {state := m.start}

end MultiMachine

/-- Polynomial time in the same input length as the original model. -/
def MultiDecides {r : Nat} (m : MultiMachine r) (p : Bound) (L : Language) : Prop :=
  ∀ x,∃ b,m.eval x [] (p.atSize x.length)=some b ∧ (L x ↔ b=true)

def MultiInP (L : Language) : Prop := ∃ (r : Nat) (m : MultiMachine r) (p : Bound),MultiDecides m p L

def MultiTotal {r : Nat} (m : MultiMachine r) (p : Bound) : Prop :=
  ∀ x w : Bits,∃ b,m.eval x w (p.atSize (x.length+w.length))=some b

def MultiVerifies {r : Nat} (m : MultiMachine r) (p size : Bound) (L : Language) : Prop :=
  MultiTotal m p ∧ ∀ x,L x ↔ ∃ w : Bits,w.length≤size.atSize x.length ∧
    m.eval x w (p.atSize (x.length+w.length))=some true

def MultiInNP (L : Language) : Prop :=
  ∃ (r : Nat) (m : MultiMachine r) (p size : Bound),MultiVerifies m p size L

end PvsNP
