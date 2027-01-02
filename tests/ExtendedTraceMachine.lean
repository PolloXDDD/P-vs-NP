import PvsNP.ExtendedTraceComplexity

set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Trace.Test
open PvsNP.CircuitCNF (constraints)
open ResolutionProof (Step)
open ResolutionProof.Trace (encodeChecked)

def f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def N : Nat := (formulaCode f).length
def records : List GateRecord := [⟨1,0,0,2⟩]
def gs := records.map GateRecord.gate
def F := f++paddedConstraints N gs

-- Both original identity-gate rows are duplicated. The actual
-- chronological proof resolves onto the fresh wire, then on it.
def steps : List Step :=
  [⟨0,0,3⟩,⟨0,2,1⟩,⟨N,6,7⟩]
def out : Formula := (ResolutionProof.run F steps).getD []
def inner := encodeChecked F steps out
def word := encode 32 records inner

example : F.length=6 := by decide
example : ResolutionProof.run F steps=some out := by decide
example : []∈out := by decide
example : recordsValid N records=true := by decide
example : readRecords word=records :=
  read_records_encode 32 records inner (by
    intro r hr
    simp [records] at hr
    subst r
    unfold RecordFits
    decide)

theorem accepted : verify (formulaCode f) word=true := by
  apply encode_verified (by decide)
  · intro r hr
    simp [records] at hr
    subst r
    unfold RecordFits
    decide
  · decide
  · exact ResolutionProof.Trace.checked_encode (f := F) (ss := steps) (t := out) (by decide) (by decide)

example : ¬Satisfiable f := sound_canonical accepted

example : ∃ (m : Machine) (p : Bound),∀ x w,
    m.eval x w (p.atSize (x.length+w.length))=some (verify x w) := machine

example : ∃ (m : Machine) (p : Bound),Total m p ∧
      ∀ x,¬LanguageOfCNF x ↔ ∃ w : Bits,
        m.eval x w (p.atSize (x.length+w.length))=some true := machine_certificate_relation

example : ∃ (u : Machine) (q : Bound),∀ x w,
    u.eval x w (q.atSize (x.length+w.length))=
      some (verify (ComputeCNF.verifierCode Syntax.machine ⟨1,1⟩ ⟨0,0⟩ x) w) :=
  composed_verifier_machine Syntax.machine ⟨1,1⟩ ⟨0,0⟩

example (short : ExtendedPolynomialBounded) : ∀ L : Language,InNP L ↔ InCoNP L :=
  np_eq_coNP_of_extended_short short

-- Sender's real extended-resolution proof, prior to changing
-- the clause numbering by padding the gate definitions.
def source : ExtendedResolution.Certificate :=
  ⟨records,[⟨0,0,3⟩,⟨0,2,1⟩,⟨N,4,5⟩]⟩
example : ExtendedResolution.verifyWord f (ExtendedResolution.encode source)=true := by decide

example : ∃ w,verify (formulaCode f) w=true ∧
    w.length≤extendedTraceCap (N+(ExtendedResolution.encode source).length) :=
  convert_extended_word (by decide)

def main : IO Unit := do
  let mut count := 0
  for a in List.range 3 do
    for t in List.range (2^(2^a)) do
      let r : GateRecord := ⟨a,0,if a==2 then 1 else 0,t⟩
      unless r.valid 2 do throw (IO.userError "record validity")
      unless gateRecord (safeGate r)==r do throw (IO.userError "safe truth table")
      unless (paddedGateFormula 2 r.gate).length==4 do throw (IO.userError "padding count")
      let original := PvsNP.CircuitCNF.gateFormula 2 r.gate
      unless (paddedGateFormula 2 r.gate).all (fun c => original.contains c) &&
        original.all (fun c => (paddedGateFormula 2 r.gate).contains c) do
        throw (IO.userError "padding changed gate premises")
      count := count+1
  -- Exercise a smaller actual static trace at runtime; the larger
  -- identity refutation above is kernel-checked, but its rectangular
  -- word would make this list-based runtime regression expensive.
  let tiny : Formula := [[]]
  let tinyRecords : List GateRecord := [⟨0,0,0,1⟩]
  let tinyF := tiny++paddedConstraints (formulaCode tiny).length (tinyRecords.map GateRecord.gate)
  let tinyInner := encodeChecked tinyF [] tinyF
  let tinyWord := encode 16 tinyRecords tinyInner
  unless verify (formulaCode tiny) tinyWord do throw (IO.userError "valid extended trace")
  unless readRecords word==records && traceWord word==inner do
    throw (IO.userError "outer header/region")
  let sat : Formula := [[⟨0,true⟩]]
  for bad in [[],[true],[false,true],tinyWord.dropLast,tinyWord++[false],
      encode 16 [⟨1,(formulaCode tiny).length,0,2⟩] tinyInner,encode 16 [⟨0,0,0,2⟩] tinyInner,
      encode 16 [⟨0,0,0,0⟩] tinyInner] do
    if verify (formulaCode tiny) bad then throw (IO.userError "accepted tampered certificate")
  if verify (formulaCode sat) tinyWord then throw (IO.userError "accepted wrong original input")
  unless verifyComplement [true] [] do throw (IO.userError "malformed original input")
  IO.println s!"{count} legal truth tables/padded gate checks; actual identity extension uses {steps.length} resolution steps."
  IO.println s!"Source: {(ExtendedResolution.encode source).length} bits; padded augmented formula: {(formulaCode F).length} bits; inner trace: {inner.length} bits; outer static certificate: {word.length} bits."
  IO.println s!"Runtime small static proof: {tinyWord.length} bits; eight tampered certificate rejections, wrong original rejected, malformed input accepted. Larger identity proof and machine clock theorem kernel-checked."

end PvsNP.CNF.ExtendedResolution.Trace.Test

def main : IO Unit := PvsNP.CNF.ExtendedResolution.Trace.Test.main
