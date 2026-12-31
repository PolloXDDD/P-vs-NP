import PvsNP.Simulation.MultiTape
import PvsNP.Simulation.ReadTwo.Sweep

/-! The same two-stack representation now simulates every
certificate-dependent transition of an arbitrary finite-tape
verifier. Both read-only head positions are preserved. -/
set_option autoImplicit false
namespace PvsNP.Simulation.Stacks.MultiTape
open PvsNP.Simulation.ReadTwo (InputPos InputMove readInput moveInput)
variable {r : Nat}

def verifierProgram (m : MultiMachine r) :
    ReadTwo.Stacks.Program (Control m.q r) (StackIndex r) where
  start := (m.start,fun _ => none)
  table qa x tops :=
    match m.transition qa.1 x.1 x.2 qa.2 with
    | .halt b => .inl b
    | .step s b i j d => .inr (nextControl s b d tops,(i,j),movePlan b d)

theorem verifier_program_run (m : MultiMachine r) (x w : Bits) (n : Nat)
    (c : MultiConfig m.q r) :
    (verifierProgram m).run x w n (configControl c) (c.input,c.cert) (configStore c)=
      m.run x w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [ReadTwo.Stacks.Program.run,MultiMachine.run]
    simp only [verifierProgram,configControl,readInput]
    cases e : m.transition c.state (load x c.input) (load w c.cert) c.read with
    | halt => rfl
    | step s b i j d =>
      change (verifierProgram m).run x w n (nextControl s b d (row (configStore c) 0))
        (i.apply c.input,j.apply c.cert) (update (movePlan b d) (configStore c))=_
      rw [control_advance c s b i j d,store_advance c s b i j d]
      exact ih (c.advance s b i j d)

theorem verifier_program_eval (m : MultiMachine r) (x w : Bits) (n : Nat) :
    (verifierProgram m).eval x w n=m.eval x w n := by
  have e := verifier_program_run m x w n {state := m.start}
  rw [initial_store] at e
  exact e

/-- All certificate tapes, including arbitrarily long ones, have
exactly the same answer or timeout at the mapped budget. -/
theorem realize_verifier (m : MultiMachine r) :
    ∃ (t : Machine) (k : Nat),0<k ∧ ∀ (x w : Bits) (n : Nat),
      t.eval x w (k*(n*(2*n+2)))=m.eval x w n := by
  obtain ⟨t,k,hk,e⟩ := (verifierProgram m).realize
  exact ⟨t,k,hk,fun x w n => (e x w n).trans (verifier_program_eval m x w n)⟩

end PvsNP.Simulation.Stacks.MultiTape
