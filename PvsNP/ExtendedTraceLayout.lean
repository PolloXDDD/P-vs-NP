import PvsNP.ExtendedTracePadding

/-! A static extended trace contains a two-field unary header,
a rectangular list of gate records, and the existing ordinary
rectangular trace. Its verifier reconstructs only conservative
extension clauses and delegates the derivation to the checked
ordinary trace relation. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Trace
open PvsNP.CircuitCNF (Gate constraints WellFormed)
open ResolutionProof (unary encodeNats)
open ResolutionProof.Mask (field tails)
open ResolutionProof.Trace (chunk fixedUnary)
open Printer (leadingOnes)

def recordWidth (w : Bits) : Nat := field w 0
def recordCount (w : Bits) : Nat := field w 1
def recordPayload (w : Bits) : Bits := tails 2 w
def recordSize (q : Nat) : Nat := 4*q

def outerHeaderOK (w : Bits) : Bool :=
  (w[leadingOnes w]?==some false) &&
    ((tails 1 w)[leadingOnes (tails 1 w)]?==some false)

def recordWord (w : Bits) : Bits :=
  (recordPayload w).take (recordSize (recordWidth w)*recordCount w)

def traceWord (w : Bits) : Bits :=
  (recordPayload w).drop (recordSize (recordWidth w)*recordCount w)

def readRecord (q : Nat) (p : Bits) (i : Nat) : GateRecord :=
  let r := chunk p (recordSize q) i
  ⟨leadingOnes (chunk r q 0),leadingOnes (chunk r q 1),
    leadingOnes (chunk r q 2),leadingOnes (chunk r q 3)⟩

def readRecords (w : Bits) : List GateRecord :=
  (List.range (recordCount w)).map (readRecord (recordWidth w) (recordWord w))

def recordsOK (n : Nat) (w : Bits) : Bool :=
  (List.finRange (recordCount w)).all fun i =>
    (readRecord (recordWidth w) (recordWord w) i.val).valid (n+i.val)

def gateCode (n : Nat) (w : Bits) : Bits :=
  (List.finRange (recordCount w)).flatMap fun i =>
    formulaCode (paddedGateFormula (n+i.val)
      (readRecord (recordWidth w) (recordWord w) i.val).gate)

def verify (x w : Bits) : Bool :=
  outerHeaderOK w && recordCount w≤recordWidth w &&
    (recordWord w).length==recordSize (recordWidth w)*recordCount w &&
    recordsOK x.length w &&
    ResolutionProof.Trace.verify (x++gateCode x.length w) (traceWord w)

theorem records_valid_index {n : Nat} {rs : List GateRecord} :
    recordsValid n rs=true ↔ ∀ i (h : i<rs.length),rs[i].valid (n+i)=true := by
  induction rs generalizing n with
  | nil => simp [recordsValid]
  | cons r rs ih =>
    simp only [recordsValid,Bool.and_eq_true_iff]
    constructor
    · rintro ⟨h,t⟩ i hi
      cases i with
      | zero => simpa using h
      | succ i =>
        have lt : i<rs.length := by simp at hi; omega
        have v := (ih.mp t) i lt
        simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1] using v
    · intro h
      refine ⟨h 0 (by simp),ih.mpr ?_⟩
      intro i hi
      have v := h (i+1) (by simp; omega)
      rw [List.getElem_cons_succ] at v
      rw [show n+1+i=n+(i+1) by omega]
      exact v

theorem read_records_length (w : Bits) : (readRecords w).length=recordCount w := by
  simp [readRecords]

theorem read_records_at (w : Bits) (i : Nat) (hi : i<recordCount w) :
    (readRecords w)[i]'(by rwa [read_records_length])=
      readRecord (recordWidth w) (recordWord w) i := by
  simp [readRecords]

theorem records_ok_exact (n : Nat) (w : Bits) :
    recordsOK n w=true ↔ recordsValid n (readRecords w)=true := by
  rw [recordsOK,List.all_eq_true,records_valid_index]
  constructor
  · intro h i hi
    have lt : i<recordCount w := by rwa [read_records_length] at hi
    rw [read_records_at w i lt]
    exact h ⟨i,lt⟩ (by simp)
  · intro h i _
    have lt : i.val<(readRecords w).length := by rw [read_records_length]; exact i.isLt
    rw [← read_records_at w i.val i.isLt]
    exact h i.val lt

/-- Index-wise formula code of the actual padded gate list. -/
theorem padded_code_finRange (n : Nat) (rs : List GateRecord) :
    formulaCode (paddedConstraints n (rs.map GateRecord.gate))=
      (List.finRange rs.length).flatMap fun i =>
        formulaCode (paddedGateFormula (n+i.val) (rs[i.val]).gate) := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,paddedConstraints,formulaCode,List.flatMap_append,List.length_cons,
      List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.getElem_cons_zero,
      Nat.add_zero,Fin.val_zero]
    have e := ih (n+1)
    unfold formulaCode at e
    rw [e]
    apply congrArg (List.append _)
    apply congrArg (fun k => (List.finRange rs.length).flatMap k)
    funext i
    simp only [Fin.val_succ,List.getElem_cons_succ]
    rw [show n+(i.val+1)=n+1+i.val by omega]

theorem indexed_code_congr (n : Nat) (rs : List GateRecord) (g : Nat)
    (r : Nat→GateRecord) (len : rs.length=g)
    (eq : ∀ i (hi : i<rs.length),rs[i]=r i) :
    (List.finRange rs.length).flatMap (fun i =>
      formulaCode (paddedGateFormula (n+i.val) (rs[i.val]).gate))=
    (List.finRange g).flatMap (fun i =>
      formulaCode (paddedGateFormula (n+i.val) (r i.val).gate)) := by
  subst g
  apply congrArg (fun k => (List.finRange rs.length).flatMap k)
  funext i
  rw [eq i.val i.isLt]

theorem parsed_code_exact (n g q : Nat) (p : Bits) :
    let rs := (List.range g).map (readRecord q p)
    formulaCode (paddedConstraints n (rs.map GateRecord.gate))=
      (List.finRange g).flatMap fun i =>
        formulaCode (paddedGateFormula (n+i.val) (readRecord q p i.val).gate) := by
  dsimp only
  rw [padded_code_finRange]
  apply indexed_code_congr n _ g (readRecord q p) (by simp)
  intro i hi
  simp [List.getElem_map,List.getElem_range]

theorem gate_code_exact (n : Nat) (w : Bits) :
    gateCode n w=formulaCode (paddedConstraints n ((readRecords w).map GateRecord.gate)) :=
  (parsed_code_exact n (recordCount w) (recordWidth w) (recordWord w)).symm

theorem sound_canonical {f : Formula} {w : Bits}
    (h : verify (formulaCode f) w=true) : ¬Satisfiable f := by
  simp only [verify,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨_,_⟩,_⟩,valid⟩,checked⟩ := h
  let N := (formulaCode f).length
  let gs := (readRecords w).map GateRecord.gate
  have wf : WellFormed N gs :=
    records_well_formed ((records_ok_exact N w).mp valid)
  have code : formulaCode (f++paddedConstraints N gs)=formulaCode f++gateCode N w := by
    rw [gate_code_exact]
    simp [formulaCode,List.flatMap_append,gs]
  obtain ⟨F,eq,unsat⟩ := ResolutionProof.Trace.sound checked
  have same : f++paddedConstraints N gs=F := formula_code_injective (code.trans eq.symm)
  have bd : BooleanPolynomial.Bounded N f := fun c hc l hl => lit_lt_formula hc hl
  intro sat
  exact unsat (same ▸ (padded_conservative bd wf).mpr sat)

end PvsNP.CNF.ExtendedResolution.Trace
