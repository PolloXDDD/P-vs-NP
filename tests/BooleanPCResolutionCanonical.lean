import PvsNP.BooleanPCResolutionCanonicalSize

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CanonicalTest
open Degree
open ParityProjection (value words)

def a : Clause := [⟨1,false⟩,⟨0,true⟩,⟨1,true⟩,⟨0,true⟩]
def b : Clause := [⟨0,true⟩,⟨1,false⟩,⟨1,true⟩]
def f : Formula := [a,b]
def inputs : List Poly := gateEquations 18 2 (packedGates 2 f)

theorem input_derived : ∀ p∈inputs, Derivable 18 3 inputs p := by
  intro p hp
  exact .input hp (cap_mono (gate_equations_cap _ _ _ p hp) (by decide))

-- Nontrivial independent chains, both signs, reordered and repeated.
example : Derivable 18 3 inputs (wireEquality 18 10 17) := by
  have aa : ClauseDerived 18 inputs 2 a :=
    allocated_clause_derived (start := 2) (f := f) (b := ⟨2,a⟩) (by decide) input_derived
  have bb : ClauseDerived 18 inputs 11 b :=
    allocated_clause_derived (start := 2) (f := f) (b := ⟨11,b⟩) (by decide) input_derived
  have bd : ∀ l∈a,l.index<2 := by
    intro l hl
    simp [a] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> decide
  exact canonical_wire_transport (n := 2) (by decide) bd (by decide)
    (show clauseWire 11 (canonicalClause 2 a)<18 from by decide) aa
    (show ClauseDerived 18 inputs 11 (canonicalClause 2 a) from bb)

def repeatedFormula : Formula :=
  [[⟨0,true⟩,⟨0,true⟩,⟨1,true⟩],[⟨0,false⟩,⟨0,false⟩],[⟨1,false⟩]]
def repeatedSteps : List ResolutionProof.Step := [⟨0,0,1⟩,⟨1,3,2⟩]

example : ∃ t,compileNormalized 2 repeatedFormula repeatedSteps=some t ∧ t.Valid 2 ∧
    Derivable (t.next 2) 3 (extensionInputs (t.next 2) 2 repeatedFormula t.gates)
      (constant (t.next 2) 1) := by
  apply compile_normalized_refutation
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

def clauses : List Clause :=
  [[],[⟨0,true⟩],[⟨0,false⟩],a,b,[⟨0,true⟩,⟨0,true⟩,⟨1,false⟩],
    [⟨1,false⟩,⟨1,false⟩],[⟨0,true⟩,⟨0,false⟩]]

def main : IO Unit := do
  let mut rows := 0
  let mut steps := 0
  for p in clauses do
    let c := canonicalClause 2 p
    unless c.length≤4 && canonicalClause 2 c==c && c.isEmpty==p.isEmpty do
      throw (IO.userError "canonical length/idempotence/empty")
    for w in words 2 do
      let gs := packedGates 2 [p,c]
      let m := 2+gs.length
      let all := assignmentBits m (PvsNP.CircuitCNF.run 2 (value w) gs)
      unless value all (clauseWire 2 p)==value all (clauseWire (clauseWire 2 p+1) c) &&
        (gateEquations m 2 gs).all (fun q => !odd (eval all q)) do
        throw (IO.userError "canonical wire model")
      rows := rows+1
    for q in clauses do
      for x in List.range 3 do
        let raw := [p,q]
        let normalized := raw.map (canonicalClause 2)
        for i in List.range 3 do
          for j in List.range 3 do
            let ss : List ResolutionProof.Step := [⟨x,i,j⟩]
            unless canonicalRun 2 normalized ss==(ResolutionProof.run raw ss).map (List.map (canonicalClause 2)) do
              throw (IO.userError "canonical run exactness")
            steps := steps+1
        unless (canonicalStepGates 2 2 x c (canonicalClause 2 q)).length≤46 do
          throw (IO.userError "normalized local gate bound")
  let raw : Formula := [[⟨0,true⟩,⟨0,true⟩,⟨1,true⟩,⟨1,true⟩],[⟨0,false⟩],[⟨1,false⟩]]
  let ss : List ResolutionProof.Step := [⟨0,0,1⟩,⟨1,3,2⟩]
  unless canonicalRun 2 (raw.map (canonicalClause 2)) ss==
    (ResolutionProof.run raw ss).map (List.map (canonicalClause 2)) do
    throw (IO.userError "multiple steps")
  let some compiled := compileNormalized 2 repeatedFormula repeatedSteps |
    throw (IO.userError "normalized compile")
  let m := compiled.next 2
  unless compiled.formula.any List.isEmpty && compiled.gates.length≤
    (1+4*2)*repeatedFormula.length+(6+20*2)*repeatedSteps.length do
    throw (IO.userError "normalized full bound")
  for w in words 2 do
    let all := assignmentBits m (PvsNP.CircuitCNF.run 2 (value w) compiled.gates)
    unless (gateEquations m 2 compiled.gates).all (fun q => !odd (eval all q)) &&
        compiled.blocks.all (fun b => value all b.wire== !clauseSat w b.clause) do
      throw (IO.userError "compiled model")
  let some empty := compileNormalized 0 [[]] [] | throw (IO.userError "empty compile")
  let F := ([[]] : Formula)++PvsNP.CircuitCNF.constraints 0 empty.gates
  let some proof := exportProof (empty.next 0) 3 F | throw (IO.userError "empty export")
  unless Calculus.verify (empty.next 0) 3 F proof do throw (IO.userError "empty verify")
  IO.println s!"Full normalized repeated-pivot compiler: {compiled.gates.length} gates, {m} variables; empty-clause export verified."
  IO.println s!"{rows} independently allocated canonical wire models, {steps} valid/invalid one-step projections, 192 gate-size checks"
  IO.println "Kernel-checked degree-three equality with repeated/reordered literals and opposite signs; multi-step projection verified."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CanonicalTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CanonicalTest.main
