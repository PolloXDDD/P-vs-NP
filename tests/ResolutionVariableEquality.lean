import PvsNP.ResolutionVariableEquality

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.VariableEqualityTest
open BooleanPolynomial (Poly)
open PvsNP.CircuitCNF (constraints WellFormed)

def p : Poly := [([true,false],1),([false,true],1),([true,true],1)]
def a := allocatedRow 2 p
def db : Formula := constraints 2 (rowGates 2 p)
def fresh := 2+(rowGates 2 p).length

theorem fit : BooleanPolynomial.Fits 2 p := by
  intro t ht
  simp [p] at ht
  rcases ht with rfl|rfl|rfl <;> decide

theorem covered : a.Covered db 2 p := allocated_row_covered fit (fun _ hp => hp)

-- No zero pin is appended to db. In particular, assignments on
-- which the original row is one must also satisfy the equality.
example : ∃ extra : List PvsNP.CircuitCNF.Gate,
    let gs := variableRawBase 2 fresh 0 a p++extra
    WellFormed fresh gs ∧ gs.length≤rawVarGateCost 2 p.length ∧
    (variableRawResult 2 fresh 0 a p).Earlier (fresh+gs.length) ∧
    ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
      ss.length≤rawVarEqualityCost 2 p.length ∧
      (variableRawResult 2 fresh 0 a p).Covered out 2 (rawVarProduct 2 0 p) ∧
      GateRows out (distributedProduct fresh a.start (monomialOutputs a.plans)) (andGate a.output 0) ∧
      WireEq out (variableRawResult 2 fresh 0 a p).output
        (distributedProduct fresh a.start (monomialOutputs a.plans)) :=
  allocated_raw_variable_equality (by decide) (by decide) fit covered (allocated_row_earlier 2 p)

open BooleanPolynomial.Calculus (reduce)

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires, ∃ v : Nat,
    WellFormed fresh gs ∧ gs.length≤variableEqualityGateCost 2 p.length (reduce (rawVarProduct 2 0 p)).length ∧
    w.Earlier (fresh+gs.length) ∧ v<fresh+gs.length ∧
    ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
      ss.length≤variableEqualityProofCost 2 p.length (reduce (rawVarProduct 2 0 p)).length ∧
      w.Covered out 2 (reduce (rawVarProduct 2 0 p)) ∧ GateRows out v (andGate a.output 0) ∧ WireEq out w.output v :=
  allocated_variable_equality (by decide) (by decide) fit covered (allocated_row_earlier 2 p)

example : reduce (rawVarProduct 2 0 p)=[([true,false],1)] := by decide

def check : Bool :=
  (ParityProjection.words 2).all fun bits =>
    let assignment := ParityProjection.value bits
    let old := PvsNP.CircuitCNF.run 2 assignment (rowGates 2 p)
    let v := PvsNP.CircuitCNF.run fresh old (variableRawBase 2 fresh 0 a p)
    let product := distributedProduct fresh a.start (monomialOutputs a.plans)
    v product == (old a.output && old 0) &&
      v product == v (variableRawResult 2 fresh 0 a p).output

example : check=true := by decide
example : ((ParityProjection.words 2).filter fun bits =>
    PvsNP.CircuitCNF.run 2 (ParityProjection.value bits) (rowGates 2 p) a.output).length=3 := by decide

end PvsNP.CNF.ResolutionProof.VariableEqualityTest

def main : IO Unit := IO.println "Four assignments, including three nonzero original-row models; allocated equality theorem checked."
