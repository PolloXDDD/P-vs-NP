import PvsNP.ExtendedPCSize

set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Test
open PvsNP.CircuitCNF (Gate constraints run)
open BooleanPolynomial.Calculus.Closure (compileNormalized assignmentBits exportProof)
open ParityProjection (value words)

def opposed : Formula := [[⟨0,true⟩],[⟨0,false⟩]]

/-- The proof actually traverses two extension clauses and resolves on
the fresh wire; it is not simply the original two-unit proof. -/
def source : Certificate :=
  ⟨[⟨1,0,0,2⟩],[⟨0,0,3⟩,⟨0,2,1⟩,⟨(formulaCode opposed).length,4,5⟩]⟩

example : verify opposed source=true := by decide
example : verifyWord opposed (encode source)=true := by decide

example : ∃ w,ExtendedPC.verifyWord opposed w=true := by
  obtain ⟨w,ok,_⟩ := ExtendedPC.simulate_resolution_word (f := opposed) (w := encode source)
    (by intro c hc; simp [opposed] at hc; rcases hc with rfl|rfl <;> decide)
    (by decide)
  exact ⟨w,ok⟩

def invalidSelf : Certificate :=
  ⟨[⟨1,(formulaCode opposed).length,0,2⟩],source.steps⟩

def invalidTable : Certificate := ⟨[⟨1,0,0,4⟩],source.steps⟩

def invalidArity : Certificate := ⟨[⟨3,0,0,0⟩],source.steps⟩

example : verify opposed invalidSelf=false := by decide
example : verify opposed invalidTable=false := by decide
example : verify opposed invalidArity=false := by decide

def checkModels (p : Certificate) (n : Nat) : IO Unit := do
  unless recordsValid n p.records do throw (IO.userError "unexpected invalid record")
  for w in words n do
    let full := run n (value w) p.gates
    unless (constraints n p.gates).all (fun c => c.any (fun l => full l.index==l.positive)) do
      throw (IO.userError "extension model")
    unless (List.range n).all (fun i => full i==value w i) do
      throw (IO.userError "original projection")

def main : IO Unit := do
  let mut tables := 0
  for a in List.range 3 do
    for t in List.range (2^(2^a)) do
      let r : GateRecord := ⟨a,0,if a==2 then 1 else 0,t⟩
      unless r.valid 2 do throw (IO.userError "valid table")
      unless gateRecord r.gate==r do throw (IO.userError "truth table conversion")
      let p : Certificate := ⟨[r],[]⟩
      unless decode (encode p)==some p do throw (IO.userError "gate word roundtrip")
      checkModels p 2
      tables := tables+1
  unless decode (encode source)==some source && verifyWord opposed (encode source) do
    throw (IO.userError "actual extended proof")
  for q in [invalidSelf,invalidTable,invalidArity,⟨source.records,[⟨0,0,99⟩]⟩] do
    unless decode (encode q)==some q && !verifyWord opposed (encode q) do
      throw (IO.userError "invalid proof/record")
  for w in [[],[true],[false,true],[true,false,false]] do
    unless (decode w).isNone do throw (IO.userError "malformed word")
  -- A tiny complete conversion is exercised with the actual exporter.
  let empty : Formula := [[]]
  let p : Certificate := ⟨[⟨0,0,0,1⟩],[]⟩
  let n := (formulaCode empty).length
  unless verifyWord empty (encode p) do throw (IO.userError "extended empty")
  let some t := compileNormalized (n+p.gates.length) (p.extended n empty) p.steps |
    throw (IO.userError "conversion")
  let gs := p.gates++t.gates
  let F := empty++constraints n gs
  let m := n+gs.length
  let some proof := exportProof m 3 F | throw (IO.userError "export")
  let cert := ExtendedPC.fromGates gs proof
  let output := ExtendedPC.encode cert
  unless ExtendedPC.verifyWord empty output do throw (IO.userError "encoded PC verification")
  IO.println s!"{tables} truth-table records, {4*tables} models, 4 invalid proof/record rejections, 4 malformed words"
  IO.println s!"Source refutation uses fresh wire, {source.steps.length} resolution instructions, {(encode source).length} bits."
  IO.println s!"Actual converted certificate: {gs.length} gates, {proof.length} polynomial instructions, {output.length} bits; verified."

end PvsNP.CNF.ExtendedResolution.Test

def main : IO Unit := PvsNP.CNF.ExtendedResolution.Test.main
