import PvsNP.WidthThreeTrace

/-! Compile the fixed-slot width reduction using the already verified
word builders for literal slots, numeric allocation and finite gate
truth tables. The result is a genuine two-input machine flag. -/
set_option autoImplicit false
namespace PvsNP.CNF.WidthThree
open Printer
open ResolutionProof.Trace (Shape Prepared)
open ExtendedResolution (GateRecord)
open ExtendedResolution.Trace (RecordPrepared safeGate gate_code_builder paddedGateFormula paddedConstraints)
open PvsNP.CircuitCNF (Gate)
variable {X : Type} {Γ : Context X}

def slotRecord (a : Nat) : Option Literal→GateRecord
  | none => ⟨1,a,0,2⟩
  | some l => ⟨2,a,l.index,if l.positive then 14 else 13⟩

theorem slot_record_gate (a : Nat) (l : Option Literal) :
    safeGate (slotRecord a l)=slotGate a l := by
  cases l with
  | none =>
    change Gate.unary a _=Gate.unary a id
    congr 1
    funext b
    cases b <;> rfl
  | some l =>
    rcases l with ⟨i,s⟩
    cases s
    · change Gate.binary a i _=Gate.binary a i _
      congr 1
      funext b c
      cases b <;> cases c <;> rfl
    · change Gate.binary a i _=Gate.binary a i _
      congr 1
      funext b c
      cases b <;> cases c <;> rfl

theorem tail_code_indexed (a : Nat) (ls : Slots) :
    formulaCode (paddedConstraints (a+1) (tailGates a ls))=
      (List.finRange ls.length).flatMap fun i =>
        formulaCode (paddedGateFormula (a+i.val+1) (slotGate (a+i.val) ls[i.val])) := by
  induction ls generalizing a with
  | nil => rfl
  | cons l ls ih =>
    simp only [tailGates,paddedConstraints,formulaCode,List.flatMap_append,List.length_cons,
      List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.getElem_cons_zero,Nat.add_zero,Fin.val_zero]
    have e := ih (a+1)
    unfold formulaCode at e
    rw [e]
    apply congrArg (List.append _)
    apply congrArg (fun k => (List.finRange ls.length).flatMap k)
    funext i
    simp only [Fin.val_succ,List.getElem_cons_succ]
    rw [show a+(i.val+1)=a+1+i.val by omega]

theorem slot_indexed_congr (a : Nat) (ls : Slots) (q : Nat)
    (r : Nat→Option Literal) (len : ls.length=q)
    (eq : ∀ k (hk : k<ls.length),ls[k]=r k) :
    (List.finRange ls.length).flatMap (fun i =>
      formulaCode (paddedGateFormula (a+i.val+1) (slotGate (a+i.val) ls[i.val])))=
    (List.finRange q).flatMap (fun i =>
      formulaCode (paddedGateFormula (a+i.val+1) (slotGate (a+i.val) (r i.val)))) := by
  subst q
  apply congrArg (fun k => (List.finRange ls.length).flatMap k)
  funext i
  rw [eq i.val i.isLt]

theorem formula_code_append (f g : Formula) :
    formulaCode (f++g)=formulaCode f++formulaCode g := by simp [formulaCode,List.flatMap_append]

theorem block_code_read (a : Nat) (s : Shape) (p : Bits) (j : Nat) :
    formulaCode (blockFormula a (readSlots s p j))=
    formulaCode (paddedGateFormula a (.constant false))++
      ((List.finRange s.q).flatMap fun i =>
        formulaCode (paddedGateFormula (a+i.val+1) (slotGate (a+i.val) (slotRead s p j i.val))))++
      clauseCode [⟨a+s.q,true⟩] := by
  rw [blockFormula,formula_code_append,blockGates,paddedConstraints,formula_code_append,tail_code_indexed]
  have h := slot_indexed_congr a (readSlots s p j) s.q (slotRead s p j) (read_slots_length _ _ _)
    (fun i hi => by simp [readSlots])
  rw [h,read_slots_length]
  simp [formulaCode]

theorem reduced_code_indexed (a q : Nat) (rows : SlotRows) (size : ∀ ls∈rows,ls.length=q) :
    formulaCode (reduceRows a rows)=
      (List.finRange rows.length).flatMap fun j =>
        formulaCode (blockFormula (a+(q+1)*j.val) rows[j.val]) := by
  induction rows generalizing a with
  | nil => rfl
  | cons ls rows ih =>
    have l := size ls (by simp)
    simp only [reduceRows,formulaCode,List.flatMap_append,List.length_cons,
      List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.getElem_cons_zero,
      Nat.mul_zero,Nat.add_zero,Fin.val_zero]
    have e := ih (a+q+1) (fun t ht => size t (by simp [ht]))
    unfold formulaCode at e
    rw [l,e]
    apply congrArg (List.append _)
    apply congrArg (fun k => (List.finRange rows.length).flatMap k)
    funext j
    simp only [Fin.val_succ,List.getElem_cons_succ]
    rw [show a+(q+1)*(j.val+1)=a+q+1+(q+1)*j.val by rw [Nat.mul_succ]; omega]

theorem rows_indexed_congr (a q : Nat) (rows : SlotRows) (m : Nat)
    (r : Nat→Slots) (len : rows.length=m)
    (eq : ∀ j (hj : j<rows.length),rows[j]=r j) :
    (List.finRange rows.length).flatMap (fun j =>
      formulaCode (blockFormula (a+(q+1)*j.val) rows[j.val]))=
    (List.finRange m).flatMap (fun j =>
      formulaCode (blockFormula (a+(q+1)*j.val) (r j.val))) := by
  subst m
  apply congrArg (fun k => (List.finRange rows.length).flatMap k)
  funext j
  rw [eq j.val j.isLt]

theorem transformed_code_read (n : Nat) (s : Shape) (p : Bits) :
    formulaCode (transformed n s p)=
      (List.finRange s.m).flatMap fun j =>
        formulaCode (blockFormula (n+(s.q+1)*j.val) (readSlots s p j.val)) := by
  unfold transformed
  rw [reduced_code_indexed n s.q _ (row_sizes s p)]
  exact rows_indexed_congr n s.q (readRows s p) s.m (readSlots s p) (read_rows_length _ _)
    (fun i hi => by simp [readRows])

theorem slot_record_builder {s : X→Shape} {p : X→Bits} (h : Prepared Γ s p)
    {j k a : X→Nat} (hj : Number Γ j) (hk : Number Γ k) (ha : Number Γ a) :
    RecordPrepared Γ (fun x => slotRecord (a x) (slotRead (s x) (p x) (j x) (k x))) := by
  have word := h.slotWord hj hk
  have act := ResolutionProof.Trace.active_builder word
  have ix := ResolutionProof.Trace.slot_index_builder word
  have sign := ResolutionProof.Trace.slot_sign_builder word
  refine ⟨?_,?_,?_,?_⟩
  · exact (act.selectNum (Number.const 2) (Number.const 1)).congr
      (fun x => by cases e : ResolutionProof.Trace.slotActive (ResolutionProof.Trace.literalSlot (s x) (p x) (j x) (k x)) <;>
        simp [slotRead,e,slotRecord])
  · exact ha.congr (fun x => by cases e : ResolutionProof.Trace.slotActive (ResolutionProof.Trace.literalSlot (s x) (p x) (j x) (k x)) <;>
      simp [slotRead,e,slotRecord])
  · exact (act.selectNum ix (Number.const 0)).congr
      (fun x => by cases e : ResolutionProof.Trace.slotActive (ResolutionProof.Trace.literalSlot (s x) (p x) (j x) (k x)) <;>
        simp [slotRead,e,slotRecord])
  · exact (act.selectNum (sign.selectNum (Number.const 14) (Number.const 13)) (Number.const 2)).congr
      (fun x => by cases e : ResolutionProof.Trace.slotActive (ResolutionProof.Trace.literalSlot (s x) (p x) (j x) (k x)) <;>
        simp [slotRead,e,slotRecord])

theorem block_builder {s : X→Shape} {p : X→Bits} (h : Prepared Γ s p)
    {j a : X→Nat} (hj : Number Γ j) (ha : Number Γ a) :
    Build Γ (fun x => formulaCode (blockFormula (a x) (readSlots (s x) (p x) (j x)))) := by
  let q := fun x => (s x).q
  have zero : RecordPrepared Γ (fun _ => (⟨0,0,0,0⟩ : GateRecord)) :=
    ⟨Number.const 0,Number.const 0,Number.const 0,Number.const 0⟩
  have first := gate_code_builder zero ha
  have prev := (ha.up q).add (Number.index h.q)
  have slot := slot_record_builder (h.up q) (hj.up q) (Number.index h.q) prev
  have tail := Build.range h.q (fun x (i : Fin (q x)) =>
    formulaCode (paddedGateFormula (a x+i.val+1)
      (safeGate (slotRecord (a x+i.val) (slotRead (s x) (p x) (j x) i.val)))))
      (gate_code_builder slot prev.succ)
  have last := ExtendedResolution.Trace.literal_code_builder (ha.add h.q) (Flag.const true)
  apply ((first.append tail).append (last.append (Build.const [false]))).congr
  intro x
  rw [block_code_read]
  simp only [slot_record_gate]
  have e : safeGate ⟨0,0,0,0⟩=.constant false := rfl
  rw [e]
  simp [clauseCode]
  rfl

theorem transformed_builder {s : X→Shape} {p : X→Bits} (h : Prepared Γ s p)
    {n : X→Nat} (hn : Number Γ n) :
    Build Γ (fun x => formulaCode (transformed (n x) (s x) (p x))) := by
  let m := fun x => (s x).m
  have a := (hn.up m).add (((h.q.up m).succ).mul (Number.index h.m))
  apply (Build.range h.m (fun x (j : Fin (m x)) =>
    formulaCode (blockFormula (n x+((s x).q+1)*j.val) (readSlots (s x) (p x) j.val)))
      (block_builder (h.up m) (Number.index h.m) a)).congr
  intro x
  exact (transformed_code_read _ _ _).symm

theorem width_builder {x w : X→Bits} (hx : Build Γ x) (hw : Build Γ w) :
    Flag Γ (fun i => verify (x i) (w i)) := by
  have q : Number Γ (fun i => (shape (w i)).q) := ResolutionProof.Mask.field_builder hw 0
  have m : Number Γ (fun i => (shape (w i)).m) := ResolutionProof.Mask.field_builder hw 1
  have payload := ResolutionProof.Mask.tails_builder hw 2
  have size : Number Γ (fun i => (shape (w i)).origSize) :=
    (q.add (Number.const 2)).mul (q.mul m)
  have h : Prepared Γ (fun i => shape (w i)) (fun i => slots (w i)) :=
    ⟨q,m,Number.const 0,payload.take size⟩
  have rest : Build Γ (fun i => inner (w i)) := ResolutionProof.Trace.drop_builder payload size
  have orig := ResolutionProof.Trace.original_builder h
  have formed := transformed_builder h hx.length
  have checked := ExtendedResolution.Trace.extended_builder formed rest
  apply ((((((ExtendedResolution.Trace.outer_header_builder hw).and (q.eq hx.length)).and (m.le q)).and
    (h.payload.length.eq size)).and (Flag.equalWords orig hx)).and checked).congr
  intro i
  simp [verify,sourceFormula,Bool.beq_eq_decide_eq]

theorem machine : ∃ (m : Machine) (p : Bound),∀ x w,
    m.eval x w (p.atSize (x.length+w.length))=some (verify x w) :=
  (width_builder two_left two_right).twoMachine

end PvsNP.CNF.WidthThree
