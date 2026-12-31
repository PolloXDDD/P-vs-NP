import PvsNP.AlphabetMachineClasses
import PvsNP.CookLevin

/-! Transfer the already verified Cook–Levin criterion to the
larger machine definitions. A linear SAT clock is explicitly a
hypothesis, not a theorem that the clock can be attained. -/
set_option autoImplicit false
namespace PvsNP
open CNF
open Simulation (Listed)

theorem multi_p_eq_np_iff_cnf : MultiPEqualsNP ↔ MultiInP LanguageOfCNF :=
  multi_p_eq_np_iff.trans (p_eq_np_iff_cnf.trans (multi_inP_iff _).symm)

theorem alphabet_p_eq_np_iff_cnf : AlphabetPEqualsNP ↔ AlphabetInP LanguageOfCNF :=
  alphabet_p_eq_np_iff.trans (p_eq_np_iff_cnf.trans (alphabet_inP_iff _).symm)

theorem multi_separation_iff_cnf_trials : ¬MultiPEqualsNP ↔ ∀ r,∃ t,CNFTrial r t :=
  (not_congr multi_p_eq_np_iff).trans separation_iff_cnf_trials

theorem alphabet_separation_iff_cnf_trials : ¬AlphabetPEqualsNP ↔ ∀ r,∃ t,CNFTrial r t :=
  (not_congr alphabet_p_eq_np_iff).trans separation_iff_cnf_trials

theorem alphabet_cook_levin : AlphabetInNP LanguageOfCNF ∧
    ∀ L,AlphabetInNP L → Reduces L LanguageOfCNF := by
  refine ⟨(alphabet_inNP_iff _).mpr cook_levin.1,?_⟩
  intro L h
  exact cook_levin.2 L ((alphabet_inNP_iff L).mp h)

def DecidesAtClock {A : Type} {r : Nat} (m : AlphabetMachine A r)
    (clock : Nat → Nat) (L : Language) : Prop :=
  ∀ x,∃ b,m.eval x [] (clock x.length)=some b ∧ (L x ↔ b=true)

theorem AlphabetMachine.run_mono {A : Type} {r : Nat} (m : AlphabetMachine A r) (x w : Bits)
    {n t : Nat} (h : n≤t) (c : AlphabetConfig A m.q r) (b : Bool)
    (e : m.run x w n c=some b) : m.run x w t c=some b := by
  induction n generalizing t c with
  | zero => simp [AlphabetMachine.run] at e
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [AlphabetMachine.run] at e ⊢
      split at e
      · exact e
      · exact ih (Nat.le_of_succ_le_succ h) _ e

theorem clock_majorant {A : Type} {r : Nat} {m : AlphabetMachine A r}
    {clock : Nat → Nat} {p : Bound} {L : Language}
    (h : DecidesAtClock m clock L) (bound : ∀ n,clock n≤p.atSize n) :
    AlphabetDecides m p L := by
  intro x
  obtain ⟨b,yes,spec⟩ := h x
  exact ⟨b,m.run_mono x [] (bound x.length) _ b yes,spec⟩

/-- Exact clock on encoded input bit lengths, not on a
representation-independent count of literal occurrences. -/
def LinearClockSAT : Prop :=
  ∃ (A : Type) (r : Nat) (m : AlphabetMachine A r),Listed A ∧
    DecidesAtClock m (fun n => 2*n+10) LanguageOfCNF

theorem linear_clock_implies_p_eq_np (h : LinearClockSAT) : PEqualsNP := by
  obtain ⟨A,r,m,listed,h⟩ := h
  have hp : AlphabetDecides m ⟨10,1⟩ LanguageOfCNF :=
    clock_majorant h (fun n => by simp [Bound.atSize]; omega)
  exact p_eq_np_iff_cnf.mpr ((alphabet_inP_iff _).mp ⟨A,r,m,⟨10,1⟩,listed,hp⟩)

end PvsNP
