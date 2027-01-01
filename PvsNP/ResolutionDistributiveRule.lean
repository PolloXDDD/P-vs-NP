import PvsNP.ResolutionPolynomialAddStep

/-! The local inductive step for distributing an AND multiplier
through an XOR accumulator. The previous equality is covered by
actual numbered clauses, and all five gates are actual definitions. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints gateFormula)

def distributionGadgetGates : List PvsNP.CircuitCNF.Gate :=
  [xorGate 0 1,andGate 0 2,andGate 1 2,andGate 4 2,xorGate 3 6]

def distributionPremises : Formula :=
  constraints 4 distributionGadgetGates++wireEqual 3 5

theorem distribution_bounded : BooleanPolynomial.Bounded 9 distributionPremises := by
  intro c hc l hl
  simp [distributionPremises,distributionGadgetGates,constraints,xorGate,andGate,gateFormula,
    wireEqual,wireClause] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl|rfl <;> decide

theorem distribution_count : distributionPremises.length≤22 := by decide

theorem distribution_entails (a : Nat→Bool)
    (h : Residual.satisfies a distributionPremises) : a 7=a 8 := by
  obtain ⟨g,e⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have eq := (wire_equal_model a 3 5).mp e
  have fixed := PvsNP.CircuitCNF.model_run 4 a distributionGadgetGates g
  have fifth := congrFun fixed 5
  simp [distributionGadgetGates,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,
    xorGate,andGate,PvsNP.CircuitCNF.Gate.eval] at fifth
  have same : PvsNP.CircuitCNF.run 4 a distributionGadgetGates 7=
      PvsNP.CircuitCNF.run 4 a distributionGadgetGates 8 := by
    simp [distributionGadgetGates,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,
      xorGate,andGate,PvsNP.CircuitCNF.Gate.eval]
    rw [eq,← fifth]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl
  rw [fixed] at same
  exact same

def distributionCost : Nat := 2*localSteps 22 9

/-- The two prefix-product wires may have distinct actual indices
with an earlier checked equality. Any aliases among other inputs
are handled by the local live-premise transport. -/
theorem compose_distribution {db : Formula} {a b x c A Z M Y C : Nat}
    (preEq : WireEq db c Z)
    (old : GateRows db A (xorGate a b))
    (pre : GateRows db Z (andGate a x))
    (term : GateRows db M (andGate b x))
    (prod : GateRows db Y (andGate A x))
    (sum : GateRows db C (xorGate c M)) :
    ∃ ss out,run db ss=some out ∧ ss.length≤distributionCost ∧ WireEq out Y C := by
  let r := localMap [a,b,x,c,A,Z,M,Y,C]
  have cov : LiveCovered (rename r distributionPremises) db := by
    change LiveCovered ((gateFormula A (xorGate a b)++
      (gateFormula Z (andGate a x)++(gateFormula M (andGate b x)++
      (gateFormula Y (andGate A x)++gateFormula C (xorGate c M)))))++wireEqual c Z) db
    exact live_append.mpr ⟨live_append.mpr ⟨old,live_append.mpr ⟨pre,live_append.mpr
      ⟨term,live_append.mpr ⟨prod,sum⟩⟩⟩⟩,eq_live preEq⟩
  exact live_alias_equality distribution_bounded distribution_count cov distribution_entails

end PvsNP.CNF.ResolutionProof
