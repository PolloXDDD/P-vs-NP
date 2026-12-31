import PvsNP.Simulation.WritableLoad
import PvsNP.WritableReverse
import PvsNP.MultiMachineCookLevin

/-! Full polynomial class invariance with initially populated writable
input/certificate tapes. The initialization overhead is charged; the
reverse embedding has no overhead. -/
set_option autoImplicit false
namespace PvsNP
open Simulation (Listed)
open CNF

def preloadBound (p : Bound) : Bound := ⟨p.c+7,max 1 p.k⟩

theorem preload_bound (p : Bound) (x w : Bits) :
    Simulation.WritableLoad.budget x w (p.atSize (x.length+w.length))≤(preloadBound p).atSize (x.length+w.length) := by
  let n := x.length+w.length
  let a := (n+1)^(max 1 p.k)
  have h1 : n+1≤a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left 1 p.k)
  have h2 : (n+1)^p.k≤a := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right 1 p.k)
  have h3 := Nat.mul_le_mul_left p.c h2
  change 2*n+5+p.c*(n+1)^p.k≤(p.c+7)*a
  rw [Nat.add_mul]
  omega

theorem loaded_simulation_bound (k : Nat) (p : Bound) (x w : Bits) :
    k*(Simulation.WritableLoad.budget x w (p.atSize (x.length+w.length)) *
      (2*Simulation.WritableLoad.budget x w (p.atSize (x.length+w.length))+2))≤
      (simulationBound k (preloadBound p)).atSize (x.length+w.length) := by
  have h := preload_bound p x w
  have h2 : 2*Simulation.WritableLoad.budget x w (p.atSize (x.length+w.length))+2≤
      2*(preloadBound p).atSize (x.length+w.length)+2 := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left k (Nat.mul_le_mul h h2))
    (simulation_bound k (preloadBound p) (x.length+w.length))

theorem writable_decides_to_original {A : Type} [Listed A] {r : Nat}
    {m : WritableMachine A r} {p : Bound} {L : Language} (h : WritableDecides m p L) :
    ∃ (t : Machine) (k : Nat),0<k ∧ Decides t (simulationBound k (preloadBound p)) L := by
  obtain ⟨t,k,hk,e⟩ := Simulation.WritableLoad.realize m
  refine ⟨t,k,hk,fun x => ?_⟩
  obtain ⟨b,yes,spec⟩ := h x
  refine ⟨b,?_,spec⟩
  exact t.run_mono x [] (loaded_simulation_bound k p x []) _ b ((e x [] _).trans yes)

theorem writable_total_to_original {A : Type} [Listed A] {r : Nat}
    {m : WritableMachine A r} {p : Bound} (h : WritableTotal m p) :
    ∃ (t : Machine) (k : Nat),0<k ∧ Total t (simulationBound k (preloadBound p)) ∧
      ∀ x w : Bits,t.eval x w ((simulationBound k (preloadBound p)).atSize (x.length+w.length))=
        m.eval x w (p.atSize (x.length+w.length)) := by
  obtain ⟨t,k,hk,e⟩ := Simulation.WritableLoad.realize m
  have same : ∀ x w : Bits,t.eval x w ((simulationBound k (preloadBound p)).atSize (x.length+w.length))=
      m.eval x w (p.atSize (x.length+w.length)) := by
    intro x w
    obtain ⟨b,yes⟩ := h x w
    exact (t.run_mono x w (loaded_simulation_bound k p x w) _ b ((e x w _).trans yes)).trans yes.symm
  refine ⟨t,k,hk,?_,same⟩
  intro x w
  obtain ⟨b,yes⟩ := h x w
  exact ⟨b,(same x w).trans yes⟩

theorem writable_verifies_to_original {A : Type} [Listed A] {r : Nat}
    {m : WritableMachine A r} {p size : Bound} {L : Language} (h : WritableVerifies m p size L) :
    ∃ (t : Machine) (k : Nat),0<k ∧ Verifies t (simulationBound k (preloadBound p)) size L := by
  obtain ⟨t,k,hk,total,same⟩ := writable_total_to_original h.1
  refine ⟨t,k,hk,total,fun x => ?_⟩
  rw [h.2 x]
  constructor <;> rintro ⟨w,hw,yes⟩ <;> refine ⟨w,hw,?_⟩
  · exact (same x w).trans yes
  · exact (same x w).symm.trans yes

theorem writable_inP_iff (L : Language) : WritableInP L ↔ InP L := by
  constructor
  · rintro ⟨A,r,m,p,listed,h⟩
    letI : Listed A := listed
    obtain ⟨t,k,_,ok⟩ := writable_decides_to_original h
    exact ⟨t,simulationBound k (preloadBound p),ok⟩
  · rintro ⟨m,p,h⟩
    exact ⟨Symbol,3,m.toWritable,p,inferInstance,fun x => by
      simpa only [Machine.writable_eval] using h x⟩

theorem writable_inNP_iff (L : Language) : WritableInNP L ↔ InNP L := by
  constructor
  · rintro ⟨A,r,m,p,size,listed,h⟩
    letI : Listed A := listed
    obtain ⟨t,k,_,ok⟩ := writable_verifies_to_original h
    exact ⟨size,t,simulationBound k (preloadBound p),ok⟩
  · rintro ⟨size,m,p,h⟩
    refine ⟨Symbol,3,m.toWritable,p,size,inferInstance,?_,?_⟩
    · intro x w
      simpa only [Machine.writable_eval] using h.1 x w
    · intro x
      simpa only [Machine.writable_eval] using h.2 x

def WritablePEqualsNP : Prop := ∀ L,WritableInP L ↔ WritableInNP L

theorem writable_p_eq_np_iff : WritablePEqualsNP ↔ PEqualsNP := by
  constructor
  · intro h L
    rw [←writable_inP_iff L,←writable_inNP_iff L]
    exact h L
  · intro h L
    rw [writable_inP_iff L,writable_inNP_iff L]
    exact h L

theorem writable_p_eq_np_iff_cnf : WritablePEqualsNP ↔ WritableInP LanguageOfCNF :=
  writable_p_eq_np_iff.trans (p_eq_np_iff_cnf.trans (writable_inP_iff _).symm)

theorem writable_separation_iff_cnf_trials : ¬WritablePEqualsNP ↔ ∀ r,∃ t,CNFTrial r t :=
  (not_congr writable_p_eq_np_iff).trans separation_iff_cnf_trials

theorem writable_cook_levin : WritableInNP LanguageOfCNF ∧
    ∀ L,WritableInNP L → Reduces L LanguageOfCNF := by
  refine ⟨(writable_inNP_iff _).mpr cook_levin.1,?_⟩
  intro L h
  exact cook_levin.2 L ((writable_inNP_iff L).mp h)

def WritableLinearClockSAT : Prop :=
  ∃ (A : Type) (r : Nat) (m : WritableMachine A r),Listed A ∧
    ∀ x,∃ b,m.eval x [] (2*x.length+10)=some b ∧ (LanguageOfCNF x ↔ b=true)

theorem writable_linear_clock_implies_p_eq_np (h : WritableLinearClockSAT) : PEqualsNP := by
  obtain ⟨A,r,m,listed,h⟩ := h
  have hp : WritableDecides m ⟨10,1⟩ LanguageOfCNF := by
    intro x
    obtain ⟨b,yes,spec⟩ := h x
    refine ⟨b,?_,spec⟩
    exact m.core.run_mono [] [] (by simp [Bound.atSize]; omega) _ b yes
  exact p_eq_np_iff_cnf.mpr ((writable_inP_iff _).mp ⟨A,r,m,⟨10,1⟩,listed,hp⟩)

end PvsNP
