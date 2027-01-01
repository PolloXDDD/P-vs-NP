import PvsNP.BooleanPCClauseInput

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.WireTest
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints run)
open ParityProjection (value words)

def localGates : List Gate := [posParentGate 0 1,negParentGate 0 2,joinGate 1 2]
def localPins : Formula := [[⟨3,false⟩],[⟨4,false⟩],[⟨5,true⟩]]
def localInputs : List Poly := extensionInputs 6 3 localPins localGates
def localFormula : Formula := localPins++constraints 3 localGates

example : Derivable 6 3 localInputs (constant 6 1) := by
  have ep : Derivable 6 3 localInputs (gateEquation 6 3 (posParentGate 0 1)) :=
    .input (by decide) (by decide)
  have en : Derivable 6 3 localInputs (gateEquation 6 4 (negParentGate 0 2)) :=
    .input (by decide) (by decide)
  have er : Derivable 6 3 localInputs (gateEquation 6 5 (joinGate 1 2)) :=
    .input (by decide) (by decide)
  have hp := bit_equation_input (m := 6) (d := 3) (i := 3) (b := false) (inputs := localInputs)
    (by decide) (by decide) (by decide)
  have hn := bit_equation_input (m := 6) (d := 3) (i := 4) (b := false) (inputs := localInputs)
    (by decide) (by decide) (by decide)
  have wrong := bit_equation_input (m := 6) (d := 3) (i := 5) (b := true) (inputs := localInputs)
    (by decide) (by decide) (by decide)
  have r := resolve_on_wires (by simp [posParentGate,Gate.valid]) (by simp [negParentGate,Gate.valid]) (by simp [joinGate,Gate.valid])
    (by decide) (by decide) (by decide) ep en er hp hn
  exact bit_equations_conflict (by decide) r wrong

def p : Clause := [⟨0,true⟩,⟨0,true⟩,⟨1,true⟩]
def n : Clause := [⟨0,false⟩,⟨0,false⟩]
def a : Clause := VariableElimination.strip 0 p
def b : Clause := VariableElimination.strip 0 n
def r : Clause := VariableElimination.resolve 0 p n
def blockFormula : Formula := [p,n,a,b,r]
def packedInputs : List Poly :=
  gateEquations 23 2 [literalGate ⟨0,true⟩,literalGate ⟨0,false⟩]++
    gateEquations 23 4 (packedGates 4 blockFormula)++
      [bitEquation 23 10 false,bitEquation 23 15 false]

theorem packed_derived : ∀ q∈gateEquations 23 4 (packedGates 4 blockFormula),
    Derivable 23 3 packedInputs q := by
  intro q hq
  exact .input (by unfold packedInputs; exact List.mem_append_left _ (List.mem_append_right _ hq))
    (cap_mono (gate_equations_cap _ _ _ q hq) (by decide))

example : Derivable 23 3 packedInputs (bitEquation 23 22 false) := by
  have pchain : ClauseDerived 23 packedInputs 4 p :=
    allocated_clause_derived (start := 4) (f := blockFormula) (b := ⟨4,p⟩) (by decide) packed_derived
  have nchain : ClauseDerived 23 packedInputs 11 n :=
    allocated_clause_derived (start := 4) (f := blockFormula) (b := ⟨11,n⟩) (by decide) packed_derived
  have achain : ClauseDerived 23 packedInputs 16 a :=
    allocated_clause_derived (start := 4) (f := blockFormula) (b := ⟨16,a⟩) (by decide) packed_derived
  have bchain : ClauseDerived 23 packedInputs 19 b :=
    allocated_clause_derived (start := 4) (f := blockFormula) (b := ⟨19,b⟩) (by decide) packed_derived
  have rchain : ClauseDerived 23 packedInputs 20 r :=
    allocated_clause_derived (start := 4) (f := blockFormula) (b := ⟨20,r⟩) (by decide) packed_derived
  have pf : Derivable 23 3 packedInputs (gateEquation 23 2 (literalGate ⟨0,true⟩)) :=
    .input (by
      unfold packedInputs
      apply List.mem_append_left
      apply List.mem_append_left
      simp only [gateEquations,List.mem_cons]
      exact Or.inl trivial) (cap_mono (gate_equation_cap _ _ _) (by decide))
  have nf : Derivable 23 3 packedInputs (gateEquation 23 3 (literalGate ⟨0,false⟩)) :=
    .input (by
      unfold packedInputs
      apply List.mem_append_left
      apply List.mem_append_left
      simp only [gateEquations,List.mem_cons]
      exact Or.inr (Or.inl trivial)) (cap_mono (gate_equation_cap _ _ _) (by decide))
  have pz : Derivable 23 3 packedInputs (bitEquation 23 (clauseWire 4 p) false) :=
    .input (by
      unfold packedInputs
      apply List.mem_append_right
      exact List.mem_cons.mpr (Or.inl rfl))
      (cap_mono (bit_equation_cap _ _ _) (by decide))
  have nz : Derivable 23 3 packedInputs (bitEquation 23 (clauseWire 11 n) false) :=
    .input (by
      unfold packedInputs
      apply List.mem_append_right
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
      (cap_mono (bit_equation_cap _ _ _) (by decide))
  have pbd : ∀ l∈p,l.index<23 := by
    intro l hl
    simp [p] at hl
    rcases hl with rfl|rfl <;> decide
  have nbd : ∀ l∈n,l.index<23 := by intro l hl; simp [n] at hl; subst l; decide
  exact resolve_named_clauses (m := 23) (x := 0) (pStart := 4) (nStart := 11) (aStart := 16) (bStart := 19) (rStart := 20) (L := 2) (K := 3) (p := p) (n := n) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) pbd nbd pf nf
    pchain nchain achain bchain rchain pz nz

def testClauses : List Clause :=
  [[],[⟨0,true⟩],[⟨0,false⟩],p,n,[⟨1,true⟩,⟨1,false⟩],
    [⟨0,true⟩,⟨1,false⟩,⟨0,true⟩,⟨2,false⟩]]

def main : IO Unit := do
  let mut clauseChecks := 0
  let mut appendChecks := 0
  let mut stripChecks := 0
  for c in testClauses do
    for w in words 3 do
      let start := 3
      let gs := clauseGates start c
      let m := start+gs.length
      let full := assignmentBits m (run start (value w) gs)
      unless value full (clauseWire start c)== !clauseSat w c &&
        (gateEquations m start gs).all (fun poly => !odd (eval full poly)) do
        throw (IO.userError "clause wire")
      clauseChecks := clauseChecks+1
      for e in testClauses do
        let result := run start (value w) (clauseGates start (c++e)) (clauseWire start (c++e))
        unless result==(falseWord (value w) c && falseWord (value w) e) do
          throw (IO.userError "concat wire")
        appendChecks := appendChecks+1
  for c in testClauses do
    for e in testClauses do
      for x in List.range 3 do
        if ResolutionProof.valid x c e then
          for w in words 3 do
            let left := falseWord (value w) c
            let right := falseWord (value w) e
            let pa := falseWord (value w) (VariableElimination.strip x c)
            let pb := falseWord (value w) (VariableElimination.strip x e)
            unless left==(!value w x && pa) && right==(value w x && pb) &&
              falseWord (value w) (VariableElimination.resolve x c e)==(pa && pb) do
              throw (IO.userError "strip regular pivot")
            stripChecks := stripChecks+1
  let some ss := exportProof 6 3 localFormula | throw (IO.userError "local proof export")
  unless Calculus.verify 6 3 localFormula ss do throw (IO.userError "local proof replay")
  IO.println s!"{clauseChecks} clause wires, {appendChecks} concatenations, {stripChecks} regular pivot identities"
  IO.println s!"Local resolution contradiction: accepted degree-three numbered proof, {ss.length} instructions."
  IO.println "Independent named chains with repeated pivot: kernel-checked local derivation."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.WireTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.WireTest.main
