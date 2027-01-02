import PvsNP.ExtendedProofEquivalence

set_option autoImplicit false
namespace PvsNP.CNF.ExtendedPC.EquivalenceTest
open PvsNP.CircuitCNF (constraints)
open BooleanPolynomial (Poly constant)
open BooleanPolynomial.Calculus.Closure (rowsCode)
open ResolutionProof (uniformFullGateCost uniformFullProofCost resolutionWordCost localSteps)

def f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def N : Nat := (formulaCode f).length

-- Fresh identity wire y=x. The source proof actually uses both
-- gate-definition clauses and both multiplier signs to derive
-- y and 1+y, then adds them to obtain one.
def p : Certificate :=
  ⟨[⟨1,0,0,2⟩],
    [.input 0,.input 1,.input 2,.input 3,
      .multiply 1 ⟨N,false⟩,.add 2 4,
      .multiply 0 ⟨N,true⟩,.add 3 6,.add 5 7]⟩

def word := encode p
def n := N+p.records.length
def F := f++constraints N p.gates

def sourceRows : List Poly :=
  (BooleanPolynomial.Calculus.replay n 3 F p.steps []).getD []

example : verifyWord f word=true := by decide
example : decode word=some p := by
  exact roundtrip _
example : BooleanPolynomial.Calculus.replay n 3 F p.steps []=some sourceRows := by decide
example : constant n 1∈sourceRows := by decide
example : sourceRows.length=9 := by decide

example : ∃ v,ExtendedResolution.verifyWord f v=true := by
  obtain ⟨b,h⟩ := reverse_degree_three_word
  obtain ⟨v,checked,_⟩ := h f word (by decide)
  exact ⟨v,checked⟩

example : ∃ v,ExtendedResolution.verifyWord f v=true ∧
    v.length≤resolutionWordCost N f.length
      (n+uniformFullGateCost n ((n+1)^3) (N+3)*p.steps.length)
      (uniformFullProofCost n ((n+1)^3) (N+3)*p.steps.length+localSteps 6 3+1) :=
  degree_three_reverse_certificate (f := f) (p := p) (by decide)

-- The general explicit-row transport also handles a source
-- ambient width that differs from the target's fixed width.
def baseSteps : List BooleanPolynomial.Calculus.Step := [.input 0,.input 1,.add 0 1]
def baseRows (width : Nat) : List Poly :=
  (BooleanPolynomial.Calculus.replay width 1 f baseSteps []).getD []

example : ∃ v,ExtendedResolution.verifyWord f v=true := by
  obtain ⟨b,h⟩ := ResolutionProof.explicit_numbered_reverse_simulation
  obtain ⟨v,checked,_⟩ := h f 1 1 baseSteps (baseRows 1) (by decide) (by decide)
  exact ⟨v,checked⟩

example : ∃ v,ExtendedResolution.verifyWord f v=true := by
  obtain ⟨b,h⟩ := ResolutionProof.explicit_numbered_reverse_simulation
  obtain ⟨v,checked,_⟩ := h f 13 1 baseSteps (baseRows 13) (by decide) (by decide)
  exact ⟨v,checked⟩

-- Tautological input has a large intermediate polynomial in the
-- recursive expansion but an empty accepted reduced row.
def tautClause : Clause := ⟨0,false⟩::(List.range 5).map fun i => ⟨i,true⟩
def tautFormula : Formula := tautClause::f
def tautSteps : List BooleanPolynomial.Calculus.Step := [.input 0,.input 1,.input 2,.add 1 2]
def tautRows : List Poly :=
  (BooleanPolynomial.Calculus.replay 5 5 tautFormula tautSteps []).getD []

example : BooleanPolynomial.Calculus.verify 5 5 tautFormula tautSteps=true := by decide
example : tautRows[0]?=some [] := by decide
example : ∃ v,ExtendedResolution.verifyWord tautFormula v=true := by
  obtain ⟨b,h⟩ := ResolutionProof.explicit_numbered_reverse_simulation
  obtain ⟨v,checked,_⟩ := h tautFormula 5 5 tautSteps tautRows (by decide) (by decide)
  exact ⟨v,checked⟩

example : WidthThreePolynomialBounded ExtendedResolution.verifyWord ↔
    WidthThreePolynomialBounded verifyWord := width_three_polynomial_bounded_iff

example : (decode [true]).isNone=true := by decide
example : (decode [false,false]).isNone=true := by decide
example : verifyWord f (encode ⟨[⟨1,N,0,2⟩],p.steps⟩)=false := by decide
example : verifyWord f (encode ⟨p.records,[.input 99]⟩)=false := by decide

def main : IO Unit := do
  IO.println s!"Accepted source: {p.records.length} fresh gate, {p.steps.length} actual instructions, {word.length} bits, {(rowsCode sourceRows).length} explicit row bits."
  IO.println s!"Ambient widths 1 and 13; tautological source width 5, {tautRows.length} actual rows, first row empty. Kernel checked both directions, rejects malformed/invalid certificates."

end PvsNP.CNF.ExtendedPC.EquivalenceTest

def main : IO Unit := PvsNP.CNF.ExtendedPC.EquivalenceTest.main
