import PvsNP.ResolutionTraceSemantics

/-! Build the entire static trace checker in the verified finite
register word language. Every input field is obtained by actual
unary parsing, slicing or bit indexing. The polynomial transition
theorem follows by the two-input machine compilation. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Trace
open Printer
open Mask (bit rowBits)
variable {X : Type} {Γ : Context X}

theorem chunk_builder {w : X → Bits} {size i : X → Nat}
    (hw : Build Γ w) (hs : Number Γ size) (hi : Number Γ i) :
    Build Γ (fun x => chunk (w x) (size x) (i x)) :=
  ((hw.drop (hs.mul hi).word).take hs).congr (fun _ => by simp [chunk])

theorem drop_builder {w : X → Bits} {n : X → Nat} (hw : Build Γ w) (hn : Number Γ n) :
    Build Γ (fun x => (w x).drop (n x)) :=
  (hw.drop hn.word).congr (fun _ => by simp)

theorem bool_eq_builder {a b : X → Bool} (ha : Flag Γ a) (hb : Flag Γ b) :
    Flag Γ (fun x => a x==b x) :=
  ((ha.and hb).or (ha.not.and hb.not)).congr (fun x => by cases a x <;> cases b x <;> rfl)

structure Prepared (Γ : Context X) (s : X → Shape) (p : X → Bits) : Prop where
  q : Number Γ (fun x => (s x).q)
  m : Number Γ (fun x => (s x).m)
  d : Number Γ (fun x => (s x).d)
  payload : Build Γ p

namespace Prepared
variable {s : X → Shape} {p : X → Bits}

theorem up (h : Prepared Γ s p) (n : X → Nat) :
    Prepared (Γ.extend n) (fun z => s z.1) (fun z => p z.1) :=
  ⟨h.q.up n,h.m.up n,h.d.up n,h.payload.up n⟩

theorem width (h : Prepared Γ s p) : Number Γ (fun x => (s x).width) := h.q.succ
theorem rows (h : Prepared Γ s p) : Number Γ (fun x => (s x).rows) := h.m.add h.d
theorem slot (h : Prepared Γ s p) : Number Γ (fun x => (s x).slotSize) := h.q.add (Number.const 2)
theorem origSize (h : Prepared Γ s p) : Number Γ (fun x => (s x).origSize) := h.slot.mul (h.q.mul h.m)
theorem dbSize (h : Prepared Γ s p) : Number Γ (fun x => (s x).dbSize) :=
  ((Number.const 2).mul h.width).mul h.rows
theorem stepSize (h : Prepared Γ s p) : Number Γ (fun x => (s x).stepSize) :=
  ((Number.const 3).mul h.q).mul h.d
theorem payloadSize (h : Prepared Γ s p) : Number Γ (fun x => (s x).payloadSize) :=
  (h.origSize.add h.dbSize).add h.stepSize

theorem dbWord (h : Prepared Γ s p) : Build Γ (fun x => Trace.dbWord (s x) (p x)) :=
  (drop_builder h.payload h.origSize).take h.dbSize

theorem stepsWord (h : Prepared Γ s p) : Build Γ (fun x => Trace.stepsWord (s x) (p x)) :=
  drop_builder h.payload (h.origSize.add h.dbSize)

theorem slotWord (h : Prepared Γ s p) {j k : X → Nat}
    (hj : Number Γ j) (hk : Number Γ k) :
    Build Γ (fun x => literalSlot (s x) (p x) (j x) (k x)) :=
  chunk_builder (chunk_builder h.payload (h.slot.mul h.q) hj) h.slot hk

theorem record (h : Prepared Γ s p) {j : X → Nat} (hj : Number Γ j) :
    Build Γ (fun x => chunk (Trace.stepsWord (s x) (p x)) (3*(s x).q) (j x)) :=
  chunk_builder h.stepsWord ((Number.const 3).mul h.q) hj

theorem stepPivot (h : Prepared Γ s p) {j : X → Nat} (hj : Number Γ j) :
    Number Γ (fun x => (getStep (s x) (p x) (j x)).pivot) :=
  leading_builder (chunk_builder (h.record hj) h.q (Number.const 0))

theorem stepPos (h : Prepared Γ s p) {j : X → Nat} (hj : Number Γ j) :
    Number Γ (fun x => (getStep (s x) (p x) (j x)).pos) :=
  leading_builder (chunk_builder (h.record hj) h.q (Number.const 1))

theorem stepNeg (h : Prepared Γ s p) {j : X → Nat} (hj : Number Γ j) :
    Number Γ (fun x => (getStep (s x) (p x) (j x)).neg) :=
  leading_builder (chunk_builder (h.record hj) h.q (Number.const 2))

end Prepared

theorem active_builder {w : X → Bits} (hw : Build Γ w) :
    Flag Γ (fun x => slotActive (w x)) :=
  (hw.bitAt (Number.const 0)).congr (fun x => by cases w x <;> rfl)

theorem slot_index_builder {w : X → Bits} (hw : Build Γ w) :
    Number Γ (fun x => (slotLiteral (w x)).index) :=
  leading_builder (drop_builder hw (Number.const 2))

theorem slot_sign_builder {w : X → Bits} (hw : Build Γ w) :
    Flag Γ (fun x => (slotLiteral (w x)).positive) :=
  hw.bitAt (Number.const 1)

theorem literal_builder {w : X → Bits} (hw : Build Γ w) :
    Build Γ (fun x => litCode (slotLiteral (w x))) := by
  have sign := slot_sign_builder hw
  have ix := (slot_index_builder hw).word
  exact (((((Build.const [true]).append sign.bit).append ix).append (Build.const [false])).append ix).append (Build.const [false]) |>.congr
    (fun _ => by simp [litCode,slotLiteral,Printer.unary,List.append_assoc])

theorem clause_builder {s : X → Shape} {p : X → Bits} (h : Prepared Γ s p)
    {j : X → Nat} (hj : Number Γ j) :
    Build Γ (fun x => clauseCode (originalClause (s x) (p x) (j x))) := by
  let n := fun x => (s x).q
  have idx := Number.index h.q
  have w := (h.up n).slotWord (hj.up n) idx
  have b := Build.range h.q (fun x (i : Fin (n x)) =>
    let slot := literalSlot (s x) (p x) (j x) i.val
    if slotActive slot then litCode (slotLiteral slot) else [])
    ((active_builder w).select (literal_builder w) (Build.const []))
  apply (b.append (Build.const [false])).congr
  intro x
  have eq : List.range (n x)=(List.finRange (n x)).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [clauseCode,originalClause]
  have helper (zs : List Nat) :
      (zs.filterMap (fun k =>
        if slotActive (literalSlot (s x) (p x) (j x) k) then
          some (slotLiteral (literalSlot (s x) (p x) (j x) k)) else none)).flatMap litCode=
      zs.flatMap (fun k =>
        if slotActive (literalSlot (s x) (p x) (j x) k) then
          litCode (slotLiteral (literalSlot (s x) (p x) (j x) k)) else []) := by
    induction zs with
    | nil => rfl
    | cons k zs ih =>
      by_cases e : slotActive (literalSlot (s x) (p x) (j x) k)=true <;> simp [e,ih]
  rw [helper]
  congr 1
  change _=(List.range (n x)).flatMap _
  rw [eq,List.flatMap_map]

theorem original_builder {s : X → Shape} {p : X → Bits} (h : Prepared Γ s p) :
    Build Γ (fun x => formulaCode (original (s x) (p x))) := by
  let n := fun x => (s x).m
  apply (Build.range h.m (fun x (j : Fin (n x)) =>
    clauseCode (originalClause (s x) (p x) j.val))
    (clause_builder (h.up n) (Number.index h.m))).congr
  intro x
  have eq : List.range (n x)=(List.finRange (n x)).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [formulaCode,original,List.flatMap_map]
  change _=(List.range (n x)).flatMap _
  rw [eq,List.flatMap_map]

theorem has_slot_builder {s : X → Shape} {p : X → Bits} (h : Prepared Γ s p)
    {j i : X → Nat} (hj : Number Γ j) (hi : Number Γ i) (b : Bool) :
    Flag Γ (fun x => hasSlot (s x) (p x) (j x) (i x) b) := by
  let n := fun x => (s x).q
  have w := (h.up n).slotWord (hj.up n) (Number.index h.q)
  have eq := (slot_index_builder w).eq (hi.up n)
  have sign := slot_sign_builder w
  have sg := bool_eq_builder sign (Flag.const b)
  apply (Flag.anyRange h.q (fun x (k : Fin (n x)) =>
    slotActive (literalSlot (s x) (p x) (j x) k.val) &&
    ((slotLiteral (literalSlot (s x) (p x) (j x) k.val)).index==i x) &&
    ((slotLiteral (literalSlot (s x) (p x) (j x) k.val)).positive==b))
    (((active_builder w).and eq).and sg |>.congr (fun _ => by simp [Bool.beq_eq_decide_eq]))).congr
  intro x
  rfl

theorem initial_builder {s : X → Shape} {p : X → Bits} (h : Prepared Γ s p)
    {j : X → Nat} (hj : Number Γ j) :
    Flag Γ (fun x => initialOK (s x) (p x) (j x)) := by
  let n := fun x => (s x).width
  let u := h.up n
  have i := Number.index h.width
  have j' := hj.up n
  have pos := bool_eq_builder
    (Mask.bit_builder u.width j' i u.dbWord true) (has_slot_builder u j' i true)
  have neg := bool_eq_builder
    (Mask.bit_builder u.width j' i u.dbWord false) (has_slot_builder u j' i false)
  exact Flag.allRange h.width (fun x (i : Fin (n x)) =>
    (bit (s x).width (dbWord (s x) (p x)) (j x) i.val true==
      hasSlot (s x) (p x) (j x) i.val true) &&
    (bit (s x).width (dbWord (s x) (p x)) (j x) i.val false==
      hasSlot (s x) (p x) (j x) i.val false)) (pos.and neg)

theorem row_builder {s : X → Shape} {p : X → Bits} (h : Prepared Γ s p)
    {j : X → Nat} (hj : Number Γ j) :
    Build Γ (fun x => rowBits (getRow (s x).width (dbWord (s x) (p x)) (j x))) := by
  let n := fun x => (s x).width
  let u := h.up n
  have idx := Number.index h.width
  have j' := hj.up n
  have pos := Mask.bit_builder u.width j' idx u.dbWord true
  have neg := Mask.bit_builder u.width j' idx u.dbWord false
  apply (Build.range h.width (fun x (i : Fin (n x)) =>
    [bit (s x).width (dbWord (s x) (p x)) (j x) i.val true,
     bit (s x).width (dbWord (s x) (p x)) (j x) i.val false])
    (pos.bit.append neg.bit)).congr
  intro x
  have e : List.range (n x)=(List.finRange (n x)).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [getRow,Mask.row_bits_map]
  change _=(List.range (n x)).flatMap _
  rw [e,List.flatMap_map]

theorem derived_builder {s : X → Shape} {p : X → Bits} (h : Prepared Γ s p)
    {j : X → Nat} (hj : Number Γ j) :
    Flag Γ (fun x => derivedOK (s x) (p x) (j x)) := by
  have k := h.m.add hj
  have v := Mask.valid_builder h.width k h.dbWord (h.stepPivot hj) (h.stepPos hj) (h.stepNeg hj)
  have r := Mask.resolved_builder h.width h.dbWord (h.stepPivot hj) (h.stepPos hj) (h.stepNeg hj)
  have eq := Flag.equalWords r (row_builder h k)
  exact (v.and eq).congr (fun _ => by simp [derivedOK,Bool.beq_eq_decide_eq])

theorem empty_builder {s : X → Shape} {p : X → Bits} (h : Prepared Γ s p)
    {j : X → Nat} (hj : Number Γ j) :
    Flag Γ (fun x => emptyOK (s x) (p x) (j x)) := by
  let n := fun x => (s x).width
  let u := h.up n
  have idx := Number.index h.width
  have j' := hj.up n
  have pos := Mask.bit_builder u.width j' idx u.dbWord true
  have neg := Mask.bit_builder u.width j' idx u.dbWord false
  exact Flag.allRange h.width (fun x (i : Fin (n x)) =>
    !bit (s x).width (dbWord (s x) (p x)) (j x) i.val true &&
    !bit (s x).width (dbWord (s x) (p x)) (j x) i.val false)
    (pos.not.and neg.not)

theorem body_builder {s : X → Shape} {p xword : X → Bits}
    (h : Prepared Γ s p) (hx : Build Γ xword) :
    Flag Γ (fun x => bodyOK (xword x) (s x) (p x)) := by
  let m := fun x => (s x).m
  let d := fun x => (s x).d
  let r := fun x => (s x).rows
  have ini := Flag.allRange h.m (fun x (j : Fin (m x)) => initialOK (s x) (p x) j.val)
    (initial_builder (h.up m) (Number.index h.m))
  have der := Flag.allRange h.d (fun x (j : Fin (d x)) => derivedOK (s x) (p x) j.val)
    (derived_builder (h.up d) (Number.index h.d))
  have emp := Flag.anyRange h.rows (fun x (j : Fin (r x)) => emptyOK (s x) (p x) j.val)
    (empty_builder (h.up r) (Number.index h.rows))
  have code := Flag.equalWords (original_builder h) hx
  have len := h.payload.length.eq h.payloadSize
  apply ((((((hx.length.le h.q).and (h.rows.le h.q)).and len).and code).and ini).and der).and emp |>.congr
  intro x
  simp [bodyOK,Bool.beq_eq_decide_eq]
  rfl

theorem header_builder {w : X → Bits} (hw : Build Γ w) :
    Flag Γ (fun x => headerOK (w x)) :=
  (((unary_delimiter hw).and (unary_delimiter (Mask.tails_builder hw 1))).and
    (unary_delimiter (Mask.tails_builder hw 2))).congr
    (fun _ => by simp [headerOK,Bool.beq_eq_decide_eq])

theorem trace_builder : Flag twoInput (fun z => verify z.1 z.2) := by
  have h : Prepared twoInput (fun z => readShape z.2) (fun z => payload z.2) :=
    ⟨Mask.field_builder two_right 0,Mask.field_builder two_right 1,
      Mask.field_builder two_right 2,Mask.tails_builder two_right 3⟩
  exact (header_builder two_right).and (body_builder h two_left)

theorem machine :
    ∃ (m : Machine) (p : Bound),∀ x w,
      m.eval x w (p.atSize (x.length+w.length))=some (verify x w) :=
  trace_builder.twoMachine

end PvsNP.CNF.ResolutionProof.Trace
