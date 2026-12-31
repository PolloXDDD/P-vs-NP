import PvsNP.MultiMachineSingle
import PvsNP.Simulation.VirtualTape
import PvsNP.Simulation.Sweep

/-! Every fixed finite family of two-way work tapes is represented
by a pair of stacks per tape, plus its current symbol in finite
control. This layer permits independent simultaneous movements;
the existing physical sweep then charges the complete simulation. -/
set_option autoImplicit false
namespace PvsNP.Simulation.Stacks.MultiTape
open Virtual
variable {r q : Nat}

abbrev StackIndex (r : Nat) := Fin r × Bool
abbrev Control (q r : Nat) := Fin q × (Fin r → Symbol)

def liftOp (j : Fin r) : Op Bool → Op (StackIndex r)
  | .clear => .clear
  | .copy s => .copy (j,s)
  | .cons b s => .cons b (j,s)
  | .drop s => .drop (j,s)

theorem lift_op_eval (j : Fin r) (o : Op Bool) (s : Store (StackIndex r)) :
    (liftOp j o).eval s=o.eval (fun side => s (j,side)) := by
  cases o <;> rfl

def configStore (c : MultiConfig q r) : Store (StackIndex r) :=
  fun js => sides (c.work js.1) (c.head js.1) js.2

def configControl (c : MultiConfig q r) : Control q r :=
  (c.state,c.read)

def movePlan (b : Fin r → Symbol) (d : Fin r → Move) : Plan (StackIndex r) :=
  fun js => liftOp js.1 (slide (d js.1) (b js.1) js.2)

def nextControl (s : Fin q) (b : Fin r → Symbol) (d : Fin r → Move)
    (tops : Row (StackIndex r)) : Control q r :=
  (s,fun j => next (d j) (b j) (fun side => tops (j,side)))

theorem control_advance (c : MultiConfig q r) (s : Fin q) (b : Fin r → Symbol)
    (i j : Move) (d : Fin r → Move) :
    nextControl s b d (row (configStore c) 0)=configControl (c.advance s b i j d) := by
  apply Prod.ext
  · rfl
  · funext h
    exact next_ok (c.work h) (c.head h) (b h) (d h)

theorem store_advance (c : MultiConfig q r) (s : Fin q) (b : Fin r → Symbol)
    (i j : Move) (d : Fin r → Move) :
    update (movePlan b d) (configStore c)=configStore (c.advance s b i j d) := by
  funext h
  obtain ⟨t,side⟩ := h
  change (liftOp t (slide (d t) (b t) side)).eval (configStore c)=_
  rw [lift_op_eval]
  exact congrFun (slide_ok (c.work t) (c.head t) (b t) (d t)) side

def program (m : MultiMachine r) : Program (Control m.q r) (StackIndex r) where
  start := (m.start,fun _ => none)
  table qa x tops :=
    match m.transition qa.1 x none qa.2 with
    | .halt b => .inl b
    | .step s b i _ d => .inr (nextControl s b d tops,i,movePlan b d)

theorem program_run (m : MultiMachine r) (x : Bits) (n : Nat) (c : MultiConfig m.q r) :
    (program m).run x n (configControl c) c.input (configStore c)=m.run x [] n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have blank : load [] c.cert=none := by simp [load]
    rw [Program.run,MultiMachine.run,blank]
    simp only [program,configControl]
    cases e : m.transition c.state (load x c.input) none c.read with
    | halt => rfl
    | step s b i j d =>
      change (program m).run x n (nextControl s b d (row (configStore c) 0))
        (i.apply c.input) (update (movePlan b d) (configStore c))=_
      rw [control_advance c s b i j d,store_advance c s b i j d]
      exact ih (c.advance s b i j d)

theorem initial_store (s : Fin q) :
    configStore ({state := s} : MultiConfig q r)=zero (StackIndex r) := by
  funext h
  obtain ⟨t,side⟩ := h
  cases side <;> rfl

theorem program_eval (m : MultiMachine r) (x : Bits) (n : Nat) :
    (program m).eval x n=m.eval x [] n := by
  have h := program_run m x n {state := m.start}
  rw [initial_store] at h
  exact h

/-- Complete simulation with one machine fixed before the input
and budget are chosen. Every halting or timeout result is exact at
the corresponding physical query budget. -/
theorem realize (m : MultiMachine r) :
    ∃ (t : Machine) (k : Nat),0<k ∧ ∀ (x w : Bits) (n : Nat),
      t.eval x w (k*(n*(2*n+2)))=m.eval x [] n := by
  obtain ⟨t,k,hk,e⟩ := (program m).realize
  exact ⟨t,k,hk,fun x w n => (e x w n).trans (program_eval m x n)⟩

end PvsNP.Simulation.Stacks.MultiTape
