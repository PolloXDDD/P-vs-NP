import PvsNP.MultiMachine

/-! The original machine is exactly the one-work-tape case,
including the certificate head and every fuel budget. -/
set_option autoImplicit false
namespace PvsNP

def MultiAction.ofSingle {q : Nat} : Action q → MultiAction q 1
  | .halt b => .halt b
  | .step s b i j d => .step s (fun _ => b) i j (fun _ => d)

def Machine.toMulti (m : Machine) : MultiMachine 1 :=
  ⟨m.q,m.start,fun s a w r => MultiAction.ofSingle (m.transition s a w (r 0))⟩

def Config.toMulti {q : Nat} (c : Config q) : MultiConfig q 1 :=
  ⟨c.state,c.input,c.cert,fun _ => c.head,fun _ => c.work⟩

theorem single_advance {q : Nat} (c : Config q) (s : Fin q) (b : Symbol) (i j d : Move) :
    (c.advance s b i j d).toMulti=c.toMulti.advance s (fun _ => b) i j (fun _ => d) := rfl

theorem Machine.to_multi_run (m : Machine) (x w : Bits) (n : Nat) (c : Config m.q) :
    m.toMulti.run x w n c.toMulti=m.run x w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [MultiMachine.run,Machine.run,toMulti,Config.toMulti,MultiConfig.read]
    cases m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | halt => rfl
    | step s b i j d =>
      change m.toMulti.run x w n (c.toMulti.advance s (fun _ => b) i j (fun _ => d))=_
      rw [←single_advance]
      exact ih _

theorem Machine.to_multi_eval (m : Machine) (x w : Bits) (n : Nat) :
    m.toMulti.eval x w n=m.eval x w n :=
  m.to_multi_run x w n {state := m.start}

theorem inP_multi {L : Language} (h : InP L) : MultiInP L := by
  obtain ⟨m,p,hm⟩ := h
  exact ⟨1,m.toMulti,p,fun x => by simpa only [Machine.to_multi_eval] using hm x⟩

theorem inNP_multi {L : Language} (h : InNP L) : MultiInNP L := by
  obtain ⟨size,m,p,hm⟩ := h
  refine ⟨1,m.toMulti,p,size,?_,?_⟩
  · intro x w
    simpa only [Machine.to_multi_eval] using hm.1 x w
  · intro x
    simpa only [Machine.to_multi_eval] using hm.2 x

end PvsNP
