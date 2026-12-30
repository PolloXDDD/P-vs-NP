import PvsNP.SelfReduction
import PvsNP.CookLevin

/-! Cost of the actual decider calls, separated from the implementation
of residual construction and adaptive orchestration. -/
set_option autoImplicit false
namespace PvsNP.CNF.SelfReduction
open Residual (assignmentBound)

def machineOracle (m : Machine) (p : Bound) (x : Bits) : Bool :=
  m.eval x [] (p.atSize x.length) == some true

theorem machine_oracle_correct {m : Machine} {p : Bound}
    (h : Decides m p LanguageOfCNF) : CorrectOracle (machineOracle m p) := by
  apply language_oracle
  intro x
  obtain ⟨b,run,ok⟩ := h x
  simp [machineOracle,run,ok]

def oracleBudget (p : Bound) (qs : List Bits) : Nat :=
  (qs.map fun q => p.atSize q.length).sum

theorem oracleBudget_le (p : Bound) (n : Nat) (qs : List Bits)
    (h : ∀ q ∈ qs, q.length≤n) :
    oracleBudget p qs≤qs.length*p.atSize n := by
  induction qs with
  | nil => simp [oracleBudget]
  | cons q qs ih =>
    have lead := p.mono (h q (by simp))
    have tail := ih (fun v hv => h v (by simp [hv]))
    simp only [oracleBudget,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

theorem call_budget (m : Machine) (p : Bound) (f : Formula) :
    oracleBudget p (extract (machineOracle m p) f).2≤
      (assignmentBound f+1)*p.atSize (formulaCode f).length :=
  Nat.le_trans (oracleBudget_le p _ _ (extract_query_size _ f))
    (Nat.mul_le_mul_right _ (extract_query_count _ f))

/-- Uniform witness extraction with a polynomial bound on the total
    decider-call transitions, conditional on a polynomial SAT decider.
    This does not include the cost of running the adaptive controller
    as one concrete Turing machine. -/
theorem conditional_machine_witnesses (eq : PEqualsNP) :
    ∃ m p, ∀ f : Formula,
      ((extract (machineOracle m p) f).1=none ↔ ¬ Satisfiable f) ∧
      (∀ w, (extract (machineOracle m p) f).1=some w →
        w.length=assignmentBound f ∧ check w f=true) ∧
      oracleBudget p (extract (machineOracle m p) f).2≤
        (assignmentBound f+1)*p.atSize (formulaCode f).length := by
  obtain ⟨m,p,h⟩ := p_eq_np_iff_cnf.mp eq
  have ok := machine_oracle_correct h
  exact ⟨m,p,fun f => ⟨extract_none_iff ok f,fun _ => extract_sound ok,call_budget m p f⟩⟩

end PvsNP.CNF.SelfReduction
