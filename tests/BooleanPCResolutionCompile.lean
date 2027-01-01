import PvsNP.BooleanPCResolutionCompileSize

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CompileTest
open Degree
open ParityProjection (words value)

def repeatedFormula : Formula :=
  [[⟨0,true⟩,⟨0,true⟩,⟨1,true⟩],[⟨0,false⟩,⟨0,false⟩],[⟨1,false⟩]]
def repeatedSteps : List ResolutionProof.Step :=
  [⟨0,0,1⟩,⟨1,3,2⟩]

example : ResolutionProof.verify repeatedFormula repeatedSteps=true := by decide

example : ∃ t,compileNamed 2 repeatedFormula repeatedSteps=some t ∧ t.Valid 2 ∧
    Derivable (t.next 2) 3 (extensionInputs (t.next 2) 2 repeatedFormula t.gates)
      (constant (t.next 2) 1) := by
  apply compile_named_refutation
  · intro c hc l hl
    simp [repeatedFormula] at hc
    rcases hc with rfl|rfl|rfl
    · simp at hl; rcases hl with rfl|rfl <;> decide
    · simp at hl; subst l; decide
    · simp at hl; subst l; decide
  · intro c hc
    simp [repeatedFormula] at hc
    rcases hc with rfl|rfl|rfl <;> decide
  · decide

def unitFormula : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def unitSteps : List ResolutionProof.Step := [⟨0,0,1⟩]

def sharedFormula : Formula :=
  [[⟨0,true⟩,⟨1,true⟩],[⟨0,false⟩],[⟨1,false⟩],[⟨0,true⟩]]
def sharedSteps : List ResolutionProof.Step :=
  [⟨0,0,1⟩,⟨1,4,2⟩,⟨0,3,1⟩,⟨1,4,2⟩]

def checkOne (start : Nat) (f : Formula) (ss : List ResolutionProof.Step) : IO Nat := do
  let original := ResolutionProof.run f ss
  let compiled := compileNamed start f ss
  unless compiled.map NamedState.formula==original do
    throw (IO.userError "compiler projection")
  match compiled with
  | none => pure 0
  | some t =>
    unless t.blocks.length==f.length+ss.length && t.gates.length≤namedMeasure t.formula do
      throw (IO.userError "compiler size")
    let m := t.next start
    for w in words start do
      let a := assignmentBits m (PvsNP.CircuitCNF.run start (value w) t.gates)
      unless (gateEquations m start t.gates).all (fun p => !odd (eval a p)) &&
        t.blocks.all (fun b => value a b.wire== !clauseSat w b.clause) do
        throw (IO.userError "compiler gate model and named outputs")
    IO.println s!"{f.length} original clauses, {ss.length} steps, {t.gates.length} extension declarations, {m} total coordinates"
    pure t.gates.length

def main : IO Unit := do
  let _ ← checkOne 2 repeatedFormula repeatedSteps
  let _ ← checkOne 1 unitFormula unitSteps
  let _ ← checkOne 2 sharedFormula sharedSteps
  let _ ← checkOne 0 [[]] []
  let mut cases := 0
  for s in List.range 5 do
    for t in List.range 5 do
      for x in List.range 3 do
        let f := sharedFormula
        let ss : List ResolutionProof.Step := [⟨x,s,t⟩]
        unless (compileNamed 2 f ss).map NamedState.formula==ResolutionProof.run f ss do
          throw (IO.userError "invalid reference/pivot handling")
        cases := cases+1
  IO.println s!"{cases} valid/invalid one-step compiler projection checks"
  let some t := compileNamed 0 [[]] [] | throw (IO.userError "empty clause compile")
  let F := ([[]] : Formula)++PvsNP.CircuitCNF.constraints 0 t.gates
  let some proof := exportProof (t.next 0) 3 F | throw (IO.userError "empty clause export")
  unless Calculus.verify (t.next 0) 3 F proof do throw (IO.userError "export verify")
  IO.println "Kernel-instantiated repeated-pivot complete refutation; actual empty-clause extension proof exported and checked."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CompileTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CompileTest.main
