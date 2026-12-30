import PvsNP.Simulation.Output

/-!
A two-way virtual head uses two stacks and one symbol in the control.
The nearest cell on each side is the top of its stack. This represents
both the mutable work tape and a read-only intermediate input.
-/
set_option autoImplicit false
namespace PvsNP.Simulation.Stacks.Virtual
open Cells

def sides (t : Tape) (i : Int) : Store Bool
  | false => fun n => t (i-1-(n : Int))
  | true => fun n => t (i+1+(n : Int))

def write (t : Tape) (i : Int) (a : Symbol) : Tape := fun j => if j=i then a else t j

theorem unchanged (t : Tape) (i : Int) : write t i (t i) = t := by
  funext j
  unfold write
  split <;> simp_all

def next (d : Move) (a : Symbol) (r : Row Bool) : Symbol :=
  match d with
  | .left => r false
  | .stay => a
  | .right => r true

def slide (d : Move) (a : Symbol) : Plan Bool :=
  match d with
  | .left => fun side => if side then .cons a true else .drop false
  | .stay => fun side => .copy side
  | .right => fun side => if side then .drop true else .cons a false

theorem next_ok (t : Tape) (i : Int) (a : Symbol) (d : Move) :
    next d a (row (sides t i) 0) = write t i a (d.apply i) := by
  cases d <;> simp [next,row,sides,write,Move.apply,show i+1≠i by omega,show i-1≠i by omega]

private theorem written (t : Tape) (i : Int) (a : Symbol) (j : Int) (h : j=i) :
    write t i a j = a := by simp [write,h]

private theorem other (t : Tape) (i : Int) (a : Symbol) (j : Int) (h : j≠i) :
    write t i a j = t j := by simp [write,h]

theorem slide_ok (t : Tape) (i : Int) (a : Symbol) (d : Move) :
    update (slide d a) (sides t i) = sides (write t i a) (d.apply i) := by
  funext side n
  cases d <;> cases side <;> cases n <;>
    simp only [slide, update, Bool.false_eq_true, ite_false, ite_true, Op.eval, sides,
      Move.apply,push,pop] <;>
    first | (symm; apply written; omega) | (rw [other _ _ _ _ (by omega)] <;> congr 1 <;> omega)

theorem next_read (t : Tape) (i : Int) (d : Move) :
    next d (t i) (row (sides t i) 0) = t (d.apply i) := by
  rw [next_ok,unchanged]

theorem slide_read (t : Tape) (i : Int) (d : Move) :
    update (slide d (t i)) (sides t i) = sides t (d.apply i) := by
  rw [slide_ok,unchanged]

theorem input_zero (x : Bits) : load x 0 = word x 0 := rfl

theorem input_left (x : Bits) : sides (load x) 0 false = empty := by
  funext n
  simp only [sides,load,empty]
  rw [ite_eq_left (by omega)]

theorem input_right (x : Bits) : sides (load x) 0 true = pop (word x) := by
  funext n
  change load x (0+1+(n:Int)) = word x (n+1)
  rw [show 0+1+(n:Int) = ((n+1 : Nat) : Int) by omega,word_load]

/-- A decider on the original machine, running from an empty certificate,
    uses one stack step for each original query, including a halt. -/
def decider (m : Machine) : Program (Fin m.q × Symbol) Bool where
  start := (m.start,none)
  table qa x r :=
    match m.transition qa.1 x none qa.2 with
    | .halt b => .inl b
    | .step u a i _ d => .inr ((u,next d a r), i, slide d a)

theorem decider_run (m : Machine) (x : Bits) (n : Nat) (c : Config m.q) :
    (decider m).run x n (c.state,c.work c.head) c.input (sides c.work c.head) =
      m.run x [] n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have blank : load [] c.cert = none := by simp [load]
    rw [Program.run,Machine.run,blank]
    simp only [decider]
    cases m.transition c.state (load x c.input) none (c.work c.head) with
    | halt => rfl
    | step u a i j d =>
      simp only [next_ok,slide_ok]
      exact ih (c.advance u a i j d)

theorem decider_eval (m : Machine) (x : Bits) (n : Nat) :
    (decider m).eval x n = m.eval x [] n := by
  have e : sides (fun _ => none) 0 = zero Bool := by funext b; cases b <;> rfl
  have h := decider_run m x n { state := m.start }
  rw [e] at h
  exact h

end PvsNP.Simulation.Stacks.Virtual
