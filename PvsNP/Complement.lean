import PvsNP.Classes

set_option autoImplicit false
namespace PvsNP

def Action.flip {q : Nat} : Action q → Action q
  | .halt b => .halt (!b)
  | .step s b i j k => .step s b i j k

abbrev Machine.flip (m : Machine) : Machine :=
  { m with transition := fun s a b c => (m.transition s a b c).flip }

theorem Machine.flip_run (m : Machine) (x w : Bits) (n : Nat) (c : Config m.q) :
    m.flip.run x w n c = (m.run x w n c).map Bool.not := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run, run]
    simp only [flip] at ih ⊢
    cases m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | halt => rfl
    | step => exact ih _

def complement (L : Language) : Language := fun x => ¬ L x

theorem InP.complement_mem {L : Language} (h : InP L) : InP (complement L) := by
  obtain ⟨m, p, dec⟩ := h
  refine ⟨m.flip, p, fun x => ?_⟩
  obtain ⟨b, r, ok⟩ := dec x
  refine ⟨!b, ?_, ?_⟩
  · unfold Machine.eval at r ⊢
    rw [Machine.flip_run, r]
    rfl
  · unfold complement
    rw [ok]
    cases b <;> simp

def InCoNP (L : Language) : Prop := InNP (complement L)

theorem p_subset_coNP {L : Language} (h : InP L) : InCoNP L :=
  p_subset_np h.complement_mem

end PvsNP
