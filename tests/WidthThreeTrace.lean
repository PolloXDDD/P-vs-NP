import PvsNP.WidthThreeComplexity

set_option autoImplicit false
namespace PvsNP.CNF.WidthThree.Test
open PvsNP.CircuitCNF (run)
open ParityProjection (words value)

def wide : Formula :=
  [[⟨0,true⟩,⟨1,false⟩,⟨2,true⟩,⟨3,false⟩,⟨0,true⟩],[],[⟨2,false⟩,⟨2,true⟩]]

example : Satisfiable (reducedFormula wide) ↔ Satisfiable wide := reduced_formula_sat _
example : ∀ c∈reducedFormula wide,c.length≤3 := reduced_formula_width wide
example : (formulaCode (reducedFormula wide)).length≤widthCap (formulaCode wide).length :=
  reduced_formula_size wide

def exampleRows : SlotRows :=
  [[some ⟨0,true⟩,none,some ⟨1,false⟩,some ⟨2,true⟩,some ⟨0,true⟩],
   [none,some ⟨2,false⟩,some ⟨2,true⟩,none,none],
   [none,none,none,none,none]]

def base : Formula := [[]]
def F := reducedFormula base
def proofSteps : List ResolutionProof.Step := [⟨1,4,0⟩,⟨2,8,9⟩]
def proofOut : Formula := (ResolutionProof.run F proofSteps).getD []
def innerTrace := ResolutionProof.Trace.encodeChecked F proofSteps proofOut
def extendedWord := ExtendedResolution.Trace.encode 0 [] innerTrace
def widthWord := encode base extendedWord

example : F.length=9 := by decide
example : ResolutionProof.run F proofSteps=some proofOut := by decide
example : []∈proofOut := by decide
theorem inner_checked : ResolutionProof.Trace.verify (formulaCode F) innerTrace=true :=
  ResolutionProof.Trace.checked_encode (by decide) (by decide)

theorem extended_checked : ExtendedResolution.Trace.verify (formulaCode F) extendedWord=true := by
  apply ExtendedResolution.Trace.encode_verified (by decide) (by simp) (by decide)
  simpa [ExtendedResolution.Trace.paddedConstraints] using inner_checked

theorem width_checked : verify (formulaCode base) widthWord=true :=
  encode_verified extended_checked

example : ¬Satisfiable base := sound_canonical width_checked

example : ∃ (m : Machine) (p : Bound),∀ x w,
    m.eval x w (p.atSize (x.length+w.length))=some (verify x w) := machine

example (short : ExtendedPC.WidthThreePolynomialBounded ExtendedPC.verifyWord) :
    ∀ L : Language,InNP L ↔ InCoNP L :=
  np_eq_coNP_of_width_three_degree_three_short short

def blockChecks : Bool :=
  (words 4).all fun bits =>
    exampleRows.all fun ls =>
      let a := value bits
      let v := run 4 a (blockGates 4 ls)
      v (4+ls.length)==holdsSlots a ls

example : blockChecks=true := by decide

def rowsChecks : Bool :=
  (words 4).all fun bits =>
    [exampleRows,exampleRows.take 2,exampleRows.take 1,[]].all fun rs =>
      let a := value bits
      let v := run 4 a (rowsGates 4 rs)
      let model := (reduceRows 4 rs).all fun c => c.any fun l => v l.index==l.positive
      model == rs.all (holdsSlots a)

example : rowsChecks=true := by decide
example : reducedFormula []=[] := by decide

def main : IO Unit := do
  unless blockChecks && rowsChecks do throw (IO.userError "OR accumulator or model projection")
  let n := (formulaCode wide).length
  unless ResolutionProof.Trace.original (sourceShape wide) (sourceSlots wide)==wide do throw (IO.userError "slot reconstruction")
  unless (reducedFormula wide).all (fun c => c.length≤3) do throw (IO.userError "clause width")
  for bad in [[],[true],[false,true]] do
    if verify (formulaCode base) bad then throw (IO.userError "malformed header")
  IO.println s!"48 actual OR block and 64 whole-formula assignment checks; wide source {n} bits, reduced formula {(reducedFormula wide).length} width-at-most-three clauses."
  IO.println s!"Empty clause: {F.length} reduced clauses; actual two-step resolution, outer width trace {widthWord.length} bits, kernel-checked."
  IO.println "Three malformed headers rejected; machine and conditional complexity theorem kernel-checked."

end PvsNP.CNF.WidthThree.Test

def main : IO Unit := PvsNP.CNF.WidthThree.Test.main
