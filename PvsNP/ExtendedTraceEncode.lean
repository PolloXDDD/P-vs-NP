import PvsNP.ExtendedTraceLayout

/-! Exact encoding of the rectangular outer gate record region,
with the existing checked trace word as its inner proof. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Trace
open PvsNP.CircuitCNF (Gate constraints WellFormed)
open ResolutionProof (unary encodeNats)
open ResolutionProof.Mask (field tails)
open ResolutionProof.Trace (chunk fixedUnary fixed_length leading_fixed chunk_flatMap flat_length)
open Printer (leadingOnes)

def RecordFits (q : Nat) (r : GateRecord) : Prop :=
  r.arity≤q ∧ r.left≤q ∧ r.right≤q ∧ r.table≤q

def encodeRecord (q : Nat) (r : GateRecord) : Bits :=
  fixedUnary q r.arity++fixedUnary q r.left++fixedUnary q r.right++fixedUnary q r.table

theorem encoded_record_length (q : Nat) (r : GateRecord) (fit : RecordFits q r) :
    (encodeRecord q r).length=recordSize q := by
  rcases fit with ⟨a,b,c,d⟩
  simp only [encodeRecord,List.length_append,fixed_length q _ a,fixed_length q _ b,
    fixed_length q _ c,fixed_length q _ d,recordSize]
  omega

theorem record_inner_chunk (q : Nat) (r : GateRecord) (j : Nat) (hj : j<4)
    (fit : RecordFits q r) :
    chunk (encodeRecord q r) q j=fixedUnary q ([r.arity,r.left,r.right,r.table][j]'(by simp; exact hj)) := by
  let xs := [r.arity,r.left,r.right,r.table]
  have h := chunk_flatMap xs (fixedUnary q) q j [] (fun i hi => by
    apply fixed_length
    rcases fit with ⟨a,b,c,d⟩
    simp [xs] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption) (by simpa [xs] using hj)
  simpa [xs,encodeRecord,List.append_assoc] using h

theorem decode_record (q : Nat) (rs : List GateRecord) (i : Nat) (hi : i<rs.length)
    (fits : ∀ r∈rs,RecordFits q r) :
    readRecord q (rs.flatMap (encodeRecord q)) i=rs[i] := by
  have fit := fits rs[i] (List.getElem_mem _)
  have h := chunk_flatMap rs (encodeRecord q) (recordSize q) i []
    (fun r hr => encoded_record_length q r (fits r hr)) hi
  have outer : chunk (rs.flatMap (encodeRecord q)) (recordSize q) i=encodeRecord q rs[i] := by simpa using h
  unfold readRecord
  rw [outer]
  dsimp only
  rw [record_inner_chunk q _ 0 (by decide) fit,
    record_inner_chunk q _ 1 (by decide) fit,
    record_inner_chunk q _ 2 (by decide) fit,
    record_inner_chunk q _ 3 (by decide) fit]
  simp only [List.getElem_cons_zero,List.getElem_cons_succ,leading_fixed]

def encode (q : Nat) (rs : List GateRecord) (inner : Bits) : Bits :=
  encodeNats [q,rs.length]++rs.flatMap (encodeRecord q)++inner

theorem outer_header_encode (q : Nat) (rs : List GateRecord) (inner : Bits) :
    outerHeaderOK (encode q rs inner)=true ∧
      recordWidth (encode q rs inner)=q ∧ recordCount (encode q rs inner)=rs.length ∧
      recordPayload (encode q rs inner)=rs.flatMap (encodeRecord q)++inner := by
  have e : encode q rs inner=unary q++(unary rs.length++(rs.flatMap (encodeRecord q)++inner)) := by
    simp [encode,encodeNats,List.append_assoc]
  rw [e]
  constructor
  · simp only [outerHeaderOK,ResolutionProof.Mask.tails,ResolutionProof.Mask.drop_unary,
      ResolutionProof.Mask.delim_unary,beq_self_eq_true,Bool.and_true]
  · simp [recordWidth,recordCount,recordPayload,ResolutionProof.Mask.tails,
      ResolutionProof.Mask.field,ResolutionProof.Mask.leading_unary,ResolutionProof.Mask.drop_unary]

theorem encoded_region_length (q : Nat) (rs : List GateRecord)
    (fit : ∀ r∈rs,RecordFits q r) :
    (rs.flatMap (encodeRecord q)).length=recordSize q*rs.length :=
  flat_length rs (encodeRecord q) (recordSize q)
    (fun r hr => encoded_record_length q r (fit r hr))

theorem outer_regions_encode (q : Nat) (rs : List GateRecord) (inner : Bits)
    (fit : ∀ r∈rs,RecordFits q r) :
    recordWord (encode q rs inner)=rs.flatMap (encodeRecord q) ∧
      traceWord (encode q rs inner)=inner := by
  obtain ⟨_,qw,g,p⟩ := outer_header_encode q rs inner
  have len := encoded_region_length q rs fit
  unfold recordWord traceWord
  rw [qw,g,p,←len]
  simp

theorem read_records_encode (q : Nat) (rs : List GateRecord) (inner : Bits)
    (fit : ∀ r∈rs,RecordFits q r) :
    readRecords (encode q rs inner)=rs := by
  obtain ⟨_,qw,g,_⟩ := outer_header_encode q rs inner
  have r := (outer_regions_encode q rs inner fit).1
  apply List.ext_getElem
  · rw [read_records_length,g]
  · intro i hi hj
    have lt : i<recordCount (encode q rs inner) := by rwa [g]
    rw [read_records_at _ i lt,qw,r]
    exact decode_record q rs i hj fit

theorem encode_verified {f : Formula} {rs : List GateRecord} {inner : Bits} {q : Nat}
    (cnt : rs.length≤q) (fit : ∀ r∈rs,RecordFits q r)
    (valid : recordsValid (formulaCode f).length rs=true)
    (checked : ResolutionProof.Trace.verify
      (formulaCode (f++paddedConstraints (formulaCode f).length (rs.map GateRecord.gate))) inner=true) :
    verify (formulaCode f) (encode q rs inner)=true := by
  obtain ⟨h,qw,g,_⟩ := outer_header_encode q rs inner
  obtain ⟨rw,tw⟩ := outer_regions_encode q rs inner fit
  have r := read_records_encode q rs inner fit
  have ok : recordsOK (formulaCode f).length (encode q rs inner)=true := by
    rw [records_ok_exact,r]
    exact valid
  have code : formulaCode f++gateCode (formulaCode f).length (encode q rs inner)=
      formulaCode (f++paddedConstraints (formulaCode f).length (rs.map GateRecord.gate)) := by
    rw [gate_code_exact,r]
    simp [formulaCode,List.flatMap_append]
  unfold verify
  rw [h,qw,g,rw,tw,ok,code,checked,encoded_region_length q rs fit]
  simp [cnt]

theorem encode_length (q : Nat) (rs : List GateRecord) (inner : Bits)
    (fit : ∀ r∈rs,RecordFits q r) :
    (encode q rs inner).length=q+1+(rs.length+1)+recordSize q*rs.length+inner.length := by
  unfold encode
  rw [List.length_append,List.length_append,ResolutionProof.encode_nats_length,encoded_region_length q rs fit]
  simp only [ResolutionProof.natWeight]

end PvsNP.CNF.ExtendedResolution.Trace
