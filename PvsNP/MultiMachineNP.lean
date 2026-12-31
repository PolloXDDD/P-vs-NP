import PvsNP.MultiMachineFixed
import PvsNP.Simulation.MultiTapeVerifier

/-! Polynomial simulation of verifiers preserves the certificate
length bound itself. Totality is needed in the reverse implication
when the larger physical budget has already halted. -/
set_option autoImplicit false
namespace PvsNP

theorem multi_total_to_original {r : Nat} {m : MultiMachine r} {p : Bound}
    (h : MultiTotal m p) :
    ∃ (t : Machine) (k : Nat),0<k ∧ Total t (simulationBound k p) ∧
      ∀ x w : Bits,t.eval x w ((simulationBound k p).atSize (x.length+w.length))=
        m.eval x w (p.atSize (x.length+w.length)) := by
  obtain ⟨t,k,hk,e⟩ := Simulation.Stacks.MultiTape.realize_verifier m
  have same : ∀ x w : Bits,t.eval x w ((simulationBound k p).atSize (x.length+w.length))=
      m.eval x w (p.atSize (x.length+w.length)) := by
    intro x w
    obtain ⟨b,yes⟩ := h x w
    have exactBudget := (e x w (p.atSize (x.length+w.length))).trans yes
    have physical := t.run_mono x w (simulation_bound k p (x.length+w.length)) _ b exactBudget
    exact physical.trans yes.symm
  refine ⟨t,k,hk,?_,same⟩
  intro x w
  obtain ⟨b,yes⟩ := h x w
  exact ⟨b,(same x w).trans yes⟩

theorem multi_verifies_to_original {r : Nat} {m : MultiMachine r} {p size : Bound} {L : Language}
    (h : MultiVerifies m p size L) :
    ∃ (t : Machine) (k : Nat),0<k ∧ Verifies t (simulationBound k p) size L := by
  obtain ⟨t,k,hk,total,same⟩ := multi_total_to_original h.1
  refine ⟨t,k,hk,total,fun x => ?_⟩
  rw [h.2 x]
  constructor <;> rintro ⟨w,hw,yes⟩ <;> refine ⟨w,hw,?_⟩
  · exact (same x w).trans yes
  · exact (same x w).symm.trans yes

theorem multi_inNP_iff (L : Language) : MultiInNP L ↔ InNP L := by
  constructor
  · rintro ⟨r,m,p,size,h⟩
    obtain ⟨t,k,_,ok⟩ := multi_verifies_to_original h
    exact ⟨size,t,simulationBound k p,ok⟩
  · exact inNP_multi

theorem fixed_multi_inNP_iff {r : Nat} (hr : 0<r) (L : Language) :
    FixedMultiInNP r L ↔ InNP L := by
  constructor
  · rintro ⟨m,p,size,h⟩
    exact (multi_inNP_iff L).mp ⟨r,m,p,size,h⟩
  · exact inNP_fixed_multi hr

def MultiPEqualsNP : Prop := ∀ L,MultiInP L ↔ MultiInNP L

theorem multi_p_eq_np_iff : MultiPEqualsNP ↔ PEqualsNP := by
  constructor
  · intro h L
    rw [←multi_inP_iff L,←multi_inNP_iff L]
    exact h L
  · intro h L
    rw [multi_inP_iff L,multi_inNP_iff L]
    exact h L

theorem fixed_multi_p_eq_np_iff {r s : Nat} (hr : 0<r) (hs : 0<s) :
    (∀ L,FixedMultiInP r L ↔ FixedMultiInNP s L) ↔ PEqualsNP := by
  constructor
  · intro h L
    rw [←fixed_multi_inP_iff hr L,←fixed_multi_inNP_iff hs L]
    exact h L
  · intro h L
    rw [fixed_multi_inP_iff hr L,fixed_multi_inNP_iff hs L]
    exact h L

end PvsNP
