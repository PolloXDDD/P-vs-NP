import PvsNP.AlphabetMachineClasses

/-! Conventional finite-tape machines, with binary input and certificate
already written on two designated writable tapes. The transition reads
only these and the other writable tapes. All heads initially stand at
cell zero. The external words are not accessible after initialization. -/
set_option autoImplicit false
namespace PvsNP
open Simulation (Listed)

inductive WritableAction (A : Type) (q r : Nat) where
  | halt (answer : Bool)
  | step (state : Fin q) (write : Fin r → A) (move : Fin r → Move)

structure WritableMachine (A : Type) (r : Nat) where
  q : Nat
  start : Fin q
  blank : A
  bit : Bool → A
  inputTape : Fin r
  certTape : Fin r
  distinct : inputTape ≠ certTape
  transition : Fin q → (Fin r → A) → WritableAction A q r

namespace WritableMachine
variable {A : Type} {r : Nat}

def core (m : WritableMachine A r) : AlphabetMachine A r :=
  ⟨m.q,m.start,m.blank,fun s _ _ rs =>
    match m.transition s rs with
    | .halt b => .halt b
    | .step u b d => .step u b .stay .stay d⟩

def embed (m : WritableMachine A r) : Symbol → A
  | none => m.blank
  | some b => m.bit b

def init (m : WritableMachine A r) (x w : Bits) : AlphabetConfig A m.q r :=
  ⟨m.start,0,0,fun _ => 0,fun j z =>
    if j=m.inputTape then m.embed (load x z)
    else if j=m.certTape then m.embed (load w z) else m.blank⟩

def eval (m : WritableMachine A r) (x w : Bits) (n : Nat) : Option Bool :=
  m.core.run [] [] n (m.init x w)

theorem run_blind (m : WritableMachine A r) (x w : Bits) (n : Nat)
    (c : AlphabetConfig A m.q r) : m.core.run x w n c=m.core.run [] [] n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [AlphabetMachine.run]
    simp only [core]
    cases m.transition c.state c.read with
    | halt => rfl
    | step s b d => exact ih (c.advance s b .stay .stay d)

end WritableMachine

def WritableDecides {A : Type} {r : Nat} (m : WritableMachine A r) (p : Bound) (L : Language) : Prop :=
  ∀ x,∃ b,m.eval x [] (p.atSize x.length)=some b ∧ (L x ↔ b=true)

def WritableTotal {A : Type} {r : Nat} (m : WritableMachine A r) (p : Bound) : Prop :=
  ∀ x w,∃ b,m.eval x w (p.atSize (x.length+w.length))=some b

def WritableVerifies {A : Type} {r : Nat} (m : WritableMachine A r) (p size : Bound) (L : Language) : Prop :=
  WritableTotal m p ∧ ∀ x,L x ↔ ∃ w : Bits,w.length≤size.atSize x.length ∧
    m.eval x w (p.atSize (x.length+w.length))=some true

def WritableInP (L : Language) : Prop :=
  ∃ (A : Type) (r : Nat) (m : WritableMachine A r) (p : Bound),Listed A ∧ WritableDecides m p L

def WritableInNP (L : Language) : Prop :=
  ∃ (A : Type) (r : Nat) (m : WritableMachine A r) (p size : Bound),Listed A ∧ WritableVerifies m p size L
end PvsNP
