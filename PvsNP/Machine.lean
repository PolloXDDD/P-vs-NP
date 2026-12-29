import Std

/-! Máquina determinista con dos cintas de lectura y una de trabajo. -/
set_option autoImplicit false
namespace PvsNP

abbrev Bits := List Bool
abbrev Language := Bits → Prop
abbrev Symbol := Option Bool
abbrev Tape := Int → Symbol

def load (s : Bits) : Tape := fun i =>
  if i < 0 then none else s[i.toNat]?

inductive Move where
  | left | stay | right

def Move.apply (d : Move) (i : Int) : Int :=
  match d with
  | .left => i - 1
  | .stay => i
  | .right => i + 1

inductive Action (q : Nat) where
  | halt (answer : Bool)
  | step (state : Fin q) (write : Symbol) (input cert work : Move)

structure Machine where
  q : Nat
  start : Fin q
  transition : Fin q → Symbol → Symbol → Symbol → Action q

structure Config (q : Nat) where
  state : Fin q
  input : Int := 0
  cert : Int := 0
  head : Int := 0
  work : Tape := fun _ => none

def Config.advance {q : Nat} (c : Config q) (s : Fin q) (b : Symbol)
    (i j k : Move) : Config q :=
  { state := s, input := i.apply c.input, cert := j.apply c.cert,
    head := k.apply c.head, work := fun z => if z = c.head then b else c.work z }

namespace Machine

/-- Cada consulta a la tabla, incluso la de parada, consume una unidad. -/
def run (m : Machine) (x w : Bits) : Nat → Config m.q → Option Bool
  | 0, _ => none
  | n + 1, c =>
    match m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | .halt b => some b
    | .step s b i j k => run m x w n (c.advance s b i j k)

def eval (m : Machine) (x w : Bits) (fuel : Nat) : Option Bool :=
  m.run x w fuel { state := m.start }

/-- Una vez obtenida la respuesta, ampliar el presupuesto no la cambia. -/
theorem run_mono (m : Machine) (x w : Bits) {n t : Nat} (h : n ≤ t)
    (c : Config m.q) (b : Bool) (r : m.run x w n c = some b) :
    m.run x w t c = some b := by
  induction n generalizing t c with
  | zero => simp [run] at r
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [run] at r ⊢
      split at r
      · exact r
      · exact ih (Nat.le_of_succ_le_succ h) _ r

/-- La segunda cinta se interpreta siempre como una cinta en blanco. -/
abbrev blind (m : Machine) : Machine :=
  { m with transition := fun s a _ d => m.transition s a none d }

theorem blind_run (m : Machine) (x w : Bits) (n : Nat) (c : Config m.q) :
    m.blind.run x w n c = m.run x [] n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have blank : load [] c.cert = none := by simp [load]
    rw [run, run, blank]
    simp only [blind] at ih ⊢
    split <;> first | rfl | apply ih

theorem blind_eval (m : Machine) (x w : Bits) (n : Nat) :
    m.blind.eval x w n = m.eval x [] n :=
  m.blind_run x w n { state := m.start }

end Machine
end PvsNP
