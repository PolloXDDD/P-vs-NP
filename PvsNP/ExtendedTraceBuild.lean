import PvsNP.ExtendedTraceSize

/-! Compile the static extended certificate verifier into the
verified finite-register word language. Gate truth tables are
finite and every generated clause is an actual bit word. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Trace
open Printer
open ResolutionProof.Trace (chunk_builder drop_builder)
variable {X : Type} {Γ : Context X}

structure OuterPrepared (Γ : Context X) (w : X→Bits) : Prop where
  q : Number Γ (fun x => recordWidth (w x))
  g : Number Γ (fun x => recordCount (w x))
  payload : Build Γ (fun x => recordPayload (w x))

namespace OuterPrepared
variable {w : X→Bits}
theorem up (h : OuterPrepared Γ w) (n : X→Nat) :
    OuterPrepared (Γ.extend n) (fun x => w x.1) :=
  ⟨h.q.up n,h.g.up n,h.payload.up n⟩

theorem size (h : OuterPrepared Γ w) :
    Number Γ (fun x => recordSize (recordWidth (w x))) :=
  (Number.const 4).mul h.q

theorem region (h : OuterPrepared Γ w) :
    Number Γ (fun x => recordSize (recordWidth (w x))*recordCount (w x)) :=
  h.size.mul h.g

theorem records (h : OuterPrepared Γ w) : Build Γ (fun x => recordWord (w x)) :=
  h.payload.take h.region

theorem inner (h : OuterPrepared Γ w) : Build Γ (fun x => traceWord (w x)) :=
  drop_builder h.payload h.region

theorem row (h : OuterPrepared Γ w) {i : X→Nat} (hi : Number Γ i) :
    Build Γ (fun x => ResolutionProof.Trace.chunk (recordWord (w x))
      (recordSize (recordWidth (w x))) (i x)) :=
  chunk_builder h.records h.size hi

theorem rowField (h : OuterPrepared Γ w) {i : X→Nat} (hi : Number Γ i) (j : Nat) :
    Number Γ (fun x => leadingOnes (ResolutionProof.Trace.chunk
      (ResolutionProof.Trace.chunk (recordWord (w x)) (recordSize (recordWidth (w x))) (i x))
      (recordWidth (w x)) j)) :=
  leading_builder (chunk_builder (h.row hi) h.q (Number.const j))
end OuterPrepared

structure RecordPrepared (Γ : Context X) (r : X→GateRecord) : Prop where
  arity : Number Γ (fun x => (r x).arity)
  left : Number Γ (fun x => (r x).left)
  right : Number Γ (fun x => (r x).right)
  table : Number Γ (fun x => (r x).table)

theorem record_builder {w : X→Bits} (h : OuterPrepared Γ w) {i : X→Nat}
    (hi : Number Γ i) :
    RecordPrepared Γ (fun x => readRecord (recordWidth (w x)) (recordWord (w x)) (i x)) :=
  ⟨h.rowField hi 0,h.rowField hi 1,h.rowField hi 2,h.rowField hi 3⟩

theorem select_flag {a b c : X→Bool} (ha : Flag Γ a) (hb : Flag Γ b) (hc : Flag Γ c) :
    Flag Γ (fun x => if a x then b x else c x) :=
  (ha.select hb.bit hc.bit).congr (fun x => by dsimp only; cases a x <;> rfl)

theorem record_valid_builder {r : X→GateRecord} (h : RecordPrepared Γ r)
    {n : X→Nat} (hn : Number Γ n) :
    Flag Γ (fun x => (r x).valid (n x)) := by
  have a0 := h.arity.eq (Number.const 0)
  have a1 := h.arity.eq (Number.const 1)
  have a2 := h.arity.eq (Number.const 2)
  have zero := ((h.left.eq (Number.const 0)).and (h.right.eq (Number.const 0))).and
    (h.table.lt (Number.const 2))
  have one := ((h.left.lt hn).and (h.right.eq (Number.const 0))).and
    (h.table.lt (Number.const 4))
  have two := ((h.left.lt hn).and (h.right.lt hn)).and (h.table.lt (Number.const 16))
  apply (select_flag a0 zero (select_flag a1 one (select_flag a2 two (Flag.const false)))).congr
  intro x
  rcases r x with ⟨a,i,j,t⟩
  cases a with
  | zero => simp [GateRecord.valid,Bool.beq_eq_decide_eq]
  | succ a =>
    cases a with
    | zero => simp [GateRecord.valid,Bool.beq_eq_decide_eq]
    | succ a =>
      cases a with
      | zero => simp [GateRecord.valid]
      | succ a => simp [GateRecord.valid]

theorem records_builder {n : X→Nat} {w : X→Bits} (hn : Number Γ n)
    (h : OuterPrepared Γ w) :
    Flag Γ (fun x => recordsOK (n x) (w x)) := by
  let g := fun x => recordCount (w x)
  exact Flag.allRange h.g (fun x (i : Fin (g x)) =>
    (readRecord (recordWidth (w x)) (recordWord (w x)) i.val).valid (n x+i.val))
    (record_valid_builder (record_builder (h.up g) (Number.index h.g))
      ((hn.up g).add (Number.index h.g)))

/-- Invalid truth tables are handled by a bounded finite test.
For every legal record these bits are exactly its truth table. -/
def safeBit (t k : Nat) : Bool :=
  ((List.range 16).filter fun j => j.testBit k).contains t

theorem safe_bit_exact {t : Nat} (lt : t<16) (k : Nat) : safeBit t k=t.testBit k := by
  apply Bool.eq_iff_iff.mpr
  simp [safeBit,lt]

theorem finite_member_builder {t : X→Nat} (ht : Number Γ t) (xs : List Nat) :
    Flag Γ (fun x => xs.contains (t x)) := by
  induction xs with
  | nil => exact Flag.const false
  | cons a as ih =>
    exact ((ht.eq (Number.const a)).or ih).congr (fun x => by
      simp [eq_comm])

theorem safe_bit_builder {t : X→Nat} (ht : Number Γ t) (k : Nat) :
    Flag Γ (fun x => safeBit (t x) k) :=
  finite_member_builder ht ((List.range 16).filter fun j => j.testBit k)

def safeGate (r : GateRecord) : PvsNP.CircuitCNF.Gate :=
  match r.arity with
  | 0 => .constant (safeBit r.table 0)
  | 1 => .unary r.left fun b => safeBit r.table (if b then 1 else 0)
  | _ => .binary r.left r.right fun a b =>
    safeBit r.table ((if a then 2 else 0)+(if b then 1 else 0))

theorem valid_safe_gate {r : GateRecord} {n : Nat} (h : r.valid n=true) :
    safeGate r=r.gate := by
  rcases r with ⟨a,i,j,t⟩
  cases a with
  | zero =>
    simp [GateRecord.valid] at h
    simp only [safeGate,GateRecord.gate]
    rw [safe_bit_exact (by omega)]
  | succ a =>
    cases a with
    | zero =>
      simp [GateRecord.valid] at h
      simp only [safeGate,GateRecord.gate]
      congr 1
      funext b
      rw [safe_bit_exact (by omega)]
    | succ a =>
      cases a with
      | zero =>
        simp [GateRecord.valid] at h
        simp only [safeGate,GateRecord.gate]
        congr 1
        funext b c
        rw [safe_bit_exact (by omega)]
      | succ a => simp [GateRecord.valid] at h

def safeGateCode (n : Nat) (w : Bits) : Bits :=
  (List.finRange (recordCount w)).flatMap fun i =>
    formulaCode (paddedGateFormula (n+i.val)
      (safeGate (readRecord (recordWidth w) (recordWord w) i.val)))

theorem safe_gate_code_eq {n : Nat} {w : Bits} (h : recordsOK n w=true) :
    safeGateCode n w=gateCode n w := by
  unfold safeGateCode gateCode
  apply congrArg (fun k => (List.finRange (recordCount w)).flatMap k)
  funext i
  have v := List.all_eq_true.mp h i (by simp)
  rw [valid_safe_gate v]

theorem literal_code_builder {i : X→Nat} {s : X→Bool} (hi : Number Γ i) (hs : Flag Γ s) :
    Build Γ (fun x => litCode ⟨i x,s x⟩) :=
  (((((Build.const [true]).append hs.bit).append hi.word).append (Build.const [false])).append
    hi.word).append (Build.const [false]) |>.congr (fun _ => by simp [litCode,Printer.unary,List.append_assoc])

theorem gate_code_builder {r : X→GateRecord} (h : RecordPrepared Γ r) {z : X→Nat}
    (hz : Number Γ z) :
    Build Γ (fun x => formulaCode (paddedGateFormula (z x) (safeGate (r x)))) := by
  have bit0 := literal_code_builder hz (safe_bit_builder h.table 0)
  have bit1 := literal_code_builder hz (safe_bit_builder h.table 1)
  have bit2 := literal_code_builder hz (safe_bit_builder h.table 2)
  have bit3 := literal_code_builder hz (safe_bit_builder h.table 3)
  have lp := literal_code_builder h.left (Flag.const true)
  have ln := literal_code_builder h.left (Flag.const false)
  have rp := literal_code_builder h.right (Flag.const true)
  have rn := literal_code_builder h.right (Flag.const false)
  have sep := Build.const (Γ := Γ) [false]
  have c := bit0.append sep
  have c4 := ((c.append c).append c).append c
  have u0 := (lp.append bit0).append sep
  have u1 := (ln.append bit1).append sep
  have u := (u0.append u1).append (u0.append u1)
  have b0 := ((lp.append rp).append bit0).append sep
  have b1 := ((lp.append rn).append bit1).append sep
  have b2 := ((ln.append rp).append bit2).append sep
  have b3 := ((ln.append rn).append bit3).append sep
  have b := ((b0.append b1).append b2).append b3
  apply ((h.arity.eq (Number.const 0)).select c4
    ((h.arity.eq (Number.const 1)).select u b)).congr
  intro x
  generalize e : r x = rr
  rcases rr with ⟨a,i,j,t⟩
  cases a with
  | zero => simp [safeGate,paddedGateFormula,formulaCode,clauseCode,List.append_assoc]
  | succ a =>
    cases a with
    | zero => simp [safeGate,paddedGateFormula,PvsNP.CircuitCNF.gateFormula,formulaCode,clauseCode,List.append_assoc]
    | succ a => simp [safeGate,paddedGateFormula,PvsNP.CircuitCNF.gateFormula,formulaCode,clauseCode,List.append_assoc]

theorem safe_gates_builder {n : X→Nat} {w : X→Bits} (hn : Number Γ n)
    (h : OuterPrepared Γ w) : Build Γ (fun x => safeGateCode (n x) (w x)) := by
  let g := fun x => recordCount (w x)
  exact Build.range h.g (fun x (i : Fin (g x)) =>
    formulaCode (paddedGateFormula (n x+i.val)
      (safeGate (readRecord (recordWidth (w x)) (recordWord (w x)) i.val))))
    (gate_code_builder (record_builder (h.up g) (Number.index h.g))
      ((hn.up g).add (Number.index h.g)))

theorem ordinary_trace_builder {x w : X→Bits} (hx : Build Γ x) (hw : Build Γ w) :
    Flag Γ (fun i => ResolutionProof.Trace.verify (x i) (w i)) := by
  have h : ResolutionProof.Trace.Prepared Γ (fun i => ResolutionProof.Trace.readShape (w i))
      (fun i => ResolutionProof.Trace.payload (w i)) :=
    ⟨ResolutionProof.Mask.field_builder hw 0,ResolutionProof.Mask.field_builder hw 1,
      ResolutionProof.Mask.field_builder hw 2,ResolutionProof.Mask.tails_builder hw 3⟩
  exact (ResolutionProof.Trace.header_builder hw).and (ResolutionProof.Trace.body_builder h hx)

theorem outer_header_builder {w : X→Bits} (hw : Build Γ w) :
    Flag Γ (fun x => outerHeaderOK (w x)) :=
  ((unary_delimiter hw).and (unary_delimiter (ResolutionProof.Mask.tails_builder hw 1))).congr
    (fun _ => by simp [outerHeaderOK,Bool.beq_eq_decide_eq])

theorem extended_builder {x w : X→Bits} (hx : Build Γ x) (hw : Build Γ w) :
    Flag Γ (fun i => verify (x i) (w i)) := by
  have h : OuterPrepared Γ w :=
    ⟨ResolutionProof.Mask.field_builder hw 0,ResolutionProof.Mask.field_builder hw 1,
      ResolutionProof.Mask.tails_builder hw 2⟩
  have valid := records_builder hx.length h
  have aug := hx.append (safe_gates_builder hx.length h)
  have checked := ordinary_trace_builder aug h.inner
  apply (((((outer_header_builder hw).and (h.g.le h.q)).and
    (h.records.length.eq h.region)).and valid).and checked).congr
  intro i
  by_cases v : recordsOK (x i).length (w i)=true
  · simp [verify,v,safe_gate_code_eq v,Bool.beq_eq_decide_eq]
  · cases h : recordsOK (x i).length (w i) <;> simp_all [verify]

theorem extended_trace_builder : Flag twoInput (fun x => verify x.1 x.2) :=
  extended_builder two_left two_right

theorem machine : ∃ (m : Machine) (p : Bound),∀ x w,
    m.eval x w (p.atSize (x.length+w.length))=some (verify x w) :=
  extended_trace_builder.twoMachine

end PvsNP.CNF.ExtendedResolution.Trace
