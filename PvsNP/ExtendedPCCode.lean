import PvsNP.ExtendedResolutionSimulation
import PvsNP.ResolutionCodeBounds

/-! Explicit bit certificates for the degree-three extended calculus.
The gate records are shared with extended resolution; each numbered
polynomial instruction has four unary-delimited fields. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedPC
open PvsNP.CircuitCNF (Gate WellFormed constraints)
open BooleanPolynomial
open BooleanPolynomial.Calculus (Step replay)
open ExtendedResolution (GateRecord recordNats decodePrefix recordsValid gateRecord)

structure Certificate where
  records : List GateRecord
  steps : List Step

def Certificate.gates (p : Certificate) : List Gate := p.records.map GateRecord.gate

def stepFields : Step → List Nat
  | .input i => [0,i,0,0]
  | .add i j => [1,i,j,0]
  | .multiply i l => [2,i,l.index,ExtendedResolution.boolNat l.positive]

def decodeSteps : List Nat → Option (List Step)
  | [] => some []
  | 0::i::0::0::ns => (decodeSteps ns).map (.input i::·)
  | 1::i::j::0::ns => (decodeSteps ns).map (.add i j::·)
  | 2::i::j::0::ns => (decodeSteps ns).map (.multiply i ⟨j,false⟩::·)
  | 2::i::j::1::ns => (decodeSteps ns).map (.multiply i ⟨j,true⟩::·)
  | _ => none

theorem steps_roundtrip (ss : List Step) :
    decodeSteps (ss.flatMap stepFields)=some ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | input i => simp [stepFields,decodeSteps,ih]
    | add i j => simp [stepFields,decodeSteps,ih]
    | multiply i l =>
      cases l with
      | mk j b => cases b <;> simp [stepFields,decodeSteps,ExtendedResolution.boolNat,ih]

def encode (p : Certificate) : Bits :=
  ResolutionProof.encodeNats
    (p.records.length::p.records.flatMap recordNats++p.steps.flatMap stepFields)

def decode (word : Bits) : Option Certificate := do
  let ns ← ResolutionProof.readNats word 0
  match ns with
  | [] => none
  | k::ns =>
    let (rs,rest) ← decodePrefix k ns
    let ss ← decodeSteps rest
    some ⟨rs,ss⟩

theorem roundtrip (p : Certificate) : decode (encode p)=some p := by
  cases p with
  | mk rs ss =>
    simp [encode,decode,ResolutionProof.read_encode,ExtendedResolution.prefix_roundtrip,steps_roundtrip]

def verify (f : Formula) (p : Certificate) : Bool :=
  let n := (formulaCode f).length
  recordsValid n p.records &&
    BooleanPolynomial.Calculus.verify (n+p.records.length) 3 (f++constraints n p.gates) p.steps

def verifyWord (f : Formula) (w : Bits) : Bool :=
  match decode w with
  | none => false
  | some p => verify f p

theorem sound {f : Formula} {p : Certificate} (h : verify f p=true) : ¬Satisfiable f := by
  obtain ⟨valid,ok⟩ := Bool.and_eq_true_iff.mp h
  have bd : Bounded (formulaCode f).length f := fun c hc l hl => lit_lt_formula hc hl
  have wf : WellFormed (formulaCode f).length p.gates := ExtendedResolution.records_well_formed valid
  exact fun sat => BooleanPolynomial.Calculus.verify_sound ok
    ((ExtendedResolution.extension_conservative bd wf).mpr sat)

theorem word_sound {f : Formula} {w : Bits} (ok : verifyWord f w=true) : ¬Satisfiable f := by
  cases e : decode w with
  | none => simp [verifyWord,e] at ok
  | some p => exact sound (by simpa [verifyWord,e] using ok)

def fromGates (gs : List Gate) (ss : List Step) : Certificate := ⟨gs.map gateRecord,ss⟩

theorem from_gates_exact (gs : List Gate) (ss : List Step) :
    (fromGates gs ss).gates=gs := ExtendedResolution.gates_of_records gs

theorem from_gates_checked {f : Formula} {gs : List Gate} {ss : List Step}
    (wf : WellFormed (formulaCode f).length gs)
    (ok : BooleanPolynomial.Calculus.verify ((formulaCode f).length+gs.length) 3
      (f++constraints (formulaCode f).length gs) ss=true) :
    verify f (fromGates gs ss)=true := by
  unfold verify
  rw [from_gates_exact]
  simp [fromGates,ExtendedResolution.records_of_gates wf,ok]

end PvsNP.CNF.ExtendedPC
