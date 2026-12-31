import PvsNP.MultiMachineP

/-! Embedding into any positive fixed tape count. The extra tapes
are synchronized copies and need not contribute to control. This
also preserves certificate-dependent runs exactly. -/
set_option autoImplicit false
namespace PvsNP

def MultiAction.replicate {q r : Nat} : Action q → MultiAction q r
  | .halt b => .halt b
  | .step s b i j d => .step s (fun _ => b) i j (fun _ => d)

def Machine.toMultiAt (m : Machine) {r : Nat} (j : Fin r) : MultiMachine r :=
  ⟨m.q,m.start,fun s a w rs => MultiAction.replicate (m.transition s a w (rs j))⟩

def Config.replicate {q : Nat} (r : Nat) (c : Config q) : MultiConfig q r :=
  ⟨c.state,c.input,c.cert,fun _ => c.head,fun _ => c.work⟩

theorem replicate_advance {q : Nat} (r : Nat) (c : Config q) (s : Fin q)
    (b : Symbol) (i j d : Move) :
    (c.advance s b i j d).replicate r=(c.replicate r).advance s (fun _ => b) i j (fun _ => d) := rfl

theorem Machine.to_multi_at_run (m : Machine) {r : Nat} (j : Fin r) (x w : Bits)
    (fuel : Nat) (c : Config m.q) :
    (m.toMultiAt j).run x w fuel (c.replicate r)=m.run x w fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [MultiMachine.run,Machine.run,toMultiAt,Config.replicate,MultiConfig.read]
    cases m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | halt => rfl
    | step s b i t d =>
      change (m.toMultiAt j).run x w n ((c.replicate r).advance s (fun _ => b) i t (fun _ => d))=_
      rw [←replicate_advance]
      exact ih _

theorem Machine.to_multi_at_eval (m : Machine) {r : Nat} (j : Fin r) (x w : Bits) (fuel : Nat) :
    (m.toMultiAt j).eval x w fuel=m.eval x w fuel :=
  m.to_multi_at_run j x w fuel {state := m.start}

theorem fixed_multi_inP_iff {r : Nat} (hr : 0<r) (L : Language) :
    FixedMultiInP r L ↔ InP L := by
  constructor
  · rintro ⟨m,p,h⟩
    exact (multi_inP_iff L).mp ⟨r,m,p,h⟩
  · rintro ⟨m,p,h⟩
    exact ⟨m.toMultiAt (⟨0,hr⟩ : Fin r),p,fun x => by simpa only [Machine.to_multi_at_eval] using h x⟩

def FixedMultiInNP (r : Nat) (L : Language) : Prop :=
  ∃ (m : MultiMachine r) (p size : Bound),MultiVerifies m p size L

theorem inNP_fixed_multi {r : Nat} (hr : 0<r) {L : Language} (h : InNP L) :
    FixedMultiInNP r L := by
  obtain ⟨size,m,p,hm⟩ := h
  refine ⟨m.toMultiAt (⟨0,hr⟩ : Fin r),p,size,?_,?_⟩
  · intro x w
    simpa only [Machine.to_multi_at_eval] using hm.1 x w
  · intro x
    simpa only [Machine.to_multi_at_eval] using hm.2 x

end PvsNP
