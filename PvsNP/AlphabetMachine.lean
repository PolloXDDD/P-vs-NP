import PvsNP.MultiMachineNP

/-! Arbitrary fixed finite work alphabets. Input and certificates
are binary words, but the work alphabet is a finite nonempty type
with a specified blank. All work cells start with that symbol. -/
set_option autoImplicit false
namespace PvsNP
open Simulation (Listed)

inductive AlphabetAction (A : Type) (q r : Nat) where
  | halt (answer : Bool)
  | step (state : Fin q) (write : Fin r → A)
      (input cert : Move) (work : Fin r → Move)

structure AlphabetMachine (A : Type) (r : Nat) where
  q : Nat
  start : Fin q
  blank : A
  transition : Fin q → Symbol → Symbol → (Fin r → A) → AlphabetAction A q r

structure AlphabetConfig (A : Type) (q r : Nat) where
  state : Fin q
  input : Int
  cert : Int
  head : Fin r → Int
  work : Fin r → Int → A

def AlphabetConfig.read {A : Type} {q r : Nat} (c : AlphabetConfig A q r) : Fin r → A :=
  fun j => c.work j (c.head j)

def AlphabetConfig.advance {A : Type} {q r : Nat} (c : AlphabetConfig A q r)
    (s : Fin q) (b : Fin r → A) (i j : Move) (d : Fin r → Move) : AlphabetConfig A q r :=
  ⟨s,i.apply c.input,j.apply c.cert,fun h => (d h).apply (c.head h),
    fun h z => if z=c.head h then b h else c.work h z⟩

namespace AlphabetMachine
variable {A : Type} {r : Nat}

def init (m : AlphabetMachine A r) : AlphabetConfig A m.q r :=
  ⟨m.start,0,0,fun _ => 0,fun _ _ => m.blank⟩

def run (m : AlphabetMachine A r) (x w : Bits) : Nat → AlphabetConfig A m.q r → Option Bool
  | 0,_ => none
  | n+1,c =>
    match m.transition c.state (load x c.input) (load w c.cert) c.read with
    | .halt b => some b
    | .step s b i j d => run m x w n (c.advance s b i j d)

def eval (m : AlphabetMachine A r) (x w : Bits) (fuel : Nat) : Option Bool :=
  m.run x w fuel m.init

end AlphabetMachine

def AlphabetDecides {A : Type} {r : Nat} (m : AlphabetMachine A r) (p : Bound) (L : Language) : Prop :=
  ∀ x,∃ b,m.eval x [] (p.atSize x.length)=some b ∧ (L x ↔ b=true)

def AlphabetTotal {A : Type} {r : Nat} (m : AlphabetMachine A r) (p : Bound) : Prop :=
  ∀ x w : Bits,∃ b,m.eval x w (p.atSize (x.length+w.length))=some b

def AlphabetVerifies {A : Type} {r : Nat} (m : AlphabetMachine A r) (p size : Bound) (L : Language) : Prop :=
  AlphabetTotal m p ∧ ∀ x,L x ↔ ∃ w : Bits,w.length≤size.atSize x.length ∧
    m.eval x w (p.atSize (x.length+w.length))=some true

def AlphabetInP (L : Language) : Prop :=
  ∃ (A : Type) (r : Nat) (m : AlphabetMachine A r) (p : Bound),Listed A ∧ AlphabetDecides m p L

def AlphabetInNP (L : Language) : Prop :=
  ∃ (A : Type) (r : Nat) (m : AlphabetMachine A r) (p size : Bound),Listed A ∧ AlphabetVerifies m p size L

end PvsNP
