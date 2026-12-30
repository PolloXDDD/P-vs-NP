import PvsNP.GroupedTrace
import PvsNP.FieldBits
import PvsNP.GroupedUpdate
import PvsNP.LinearRows
import PvsNP.FastTrace

/-! Use linear head validity with the verified grouped edge constraints. -/
set_option autoImplicit false
namespace PvsNP.CompactTrace
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (Selected model_flatMap)
open Window (Row Snapshot)
open RowCNF (rowBase Matches)
open TapeCNF (TapeMatches)
open SynthesisTable (Table)
open FastTrace (auxBase EdgeMatches)
def fieldBase (q start i : Nat) := start+i*FieldBits.width q

def FieldMatches {q B T : Nat} (a : Assignment) (base : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) : Prop :=
  ∀ i : Fin T, FieldBits.FieldMatches a (fieldBase q base i.val) (FastRead.selected t x (rows i.castSucc))

def edgesFormula (q B T base start xb aux fieldStart : Nat) : Formula :=
  (List.finRange T).flatMap fun i =>
    FieldBits.formula q B (auxBase q aux i.val) base
      (rowBase q B start i.val) (rowBase q B start (i.val+1)) xb (fieldBase q fieldStart i.val)

def traceFormula {q : Nat} (hq : 0<q) (B T base start xb aux prefixBase fieldStart : Nat) (b : Bool) : Formula :=
  LinearRows.rowsFormula q B T start prefixBase ++ edgesFormula q B T base start xb aux fieldStart ++
    TraceCNF.fixedSnapshot (rowBase q B start 0) ⟨Window.initial (SymbolicTrace.initialMachine hq) B,none⟩ ++
    SymbolicTrace.outputFormula q B (rowBase q B start T) b

theorem trace_correct {q B T base start xb aux prefixBase fieldStart : Nat} (hq : 0<q)
    {a : Assignment} {t : Table q} {x w : Row B}
    (hm : SynthesisTable.Matches a base t) (hx : TapeMatches a xb x) (b : Bool) :
    Model a (traceFormula hq B T base start xb aux prefixBase fieldStart b) ↔
      ∃ rows : Fin (T+1) → Snapshot q B,
        (∀ i, Matches a (rowBase q B start i.val) (rows i)) ∧ LinearRows.RowsPrefixes a prefixBase rows ∧ EdgeMatches a aux t x rows ∧ FieldMatches a fieldStart t x rows ∧
        TraceCNF.Chain (TrialNormal.machine hq (SynthesisTable.program t)) x w rows ∧
        rows 0=⟨Window.initial (TrialNormal.machine hq (SynthesisTable.program t)) B,none⟩ ∧
        (rows (Fin.last T)).result=some b := by
  simp only [traceFormula,model_append,LinearRows.rowsFormula,edgesFormula,model_flatMap]
  constructor
  · rintro ⟨⟨⟨hr,he⟩,hi⟩,hf⟩
    classical
    have choose (i : Fin (T+1)) := (LinearRows.row_correct _ _ _ _ _).mp (hr i (by simp))
    let rows : Fin (T+1) → Snapshot q B := fun i => Classical.choose (choose i)
    have matchRow (i : Fin (T+1)) : Matches a (rowBase q B start i.val) (rows i) :=
      (Classical.choose_spec (choose i)).1
    have pre : LinearRows.RowsPrefixes a prefixBase rows := fun i => (Classical.choose_spec (choose i)).2
    have e (i : Fin T) := (FieldBits.formula_correct (w:=w) hq (matchRow i.castSucc) (matchRow i.succ) hx hm).mp (he i (by simp))
    refine ⟨rows,matchRow,pre,?_,?_,?_,?_,?_⟩
    · intro i
      obtain ⟨h₁,h₂,h₃,_,_⟩ := e i
      exact ⟨h₁,h₂,h₃⟩
    · intro i
      exact (e i).2.2.2.1
    · intro i
      exact (e i).2.2.2.2
    · exact (TraceCNF.fixedSnapshot_correct (matchRow 0)).mp hi
    · exact (SymbolicTrace.output_correct (matchRow (Fin.last T)) b).mp hf
  · rintro ⟨rows,hr,hpre,he,hfields,hc,hi,hf⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i _
      exact (LinearRows.row_correct _ _ _ _ _).mpr ⟨rows i,hr i,hpre i⟩
    · intro i _
      obtain ⟨h₁,h₂,h₃⟩ := he i
      exact (FieldBits.formula_correct hq (hr i.castSucc) (hr i.succ) hx hm).mpr ⟨h₁,h₂,h₃,hfields i,hc i⟩
    · exact (TraceCNF.fixedSnapshot_correct (hr 0)).mpr hi
    · exact (SymbolicTrace.output_correct (hr (Fin.last T)) b).mpr hf

/-- Index arithmetic selects exactly one local auxiliary block. -/
noncomputable def encodeFields {q B T : Nat} (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) (fallback : Assignment) : Assignment :=
  fun v =>
    let k := (v-aux)/FieldBits.width q
    if h : aux≤v ∧ k<T then
      FieldBits.encode (fieldBase q aux k) (FastRead.selected t x (rows (Fin.castSucc ⟨k,h.2⟩))) fallback v
    else fallback v

theorem field_width_pos (q : Nat) : 0<FieldBits.width q := by unfold FieldBits.width; omega

theorem index_of {q aux : Nat} (i v : Nat)
    (lo : fieldBase q aux i≤v) (hi : v<fieldBase q aux i+FieldBits.width q) :
    (v-aux)/FieldBits.width q=i := by
  unfold fieldBase at lo hi
  apply Nat.le_antisymm
  · have h : (v-aux)/FieldBits.width q < i+1 := by
      apply (Nat.div_lt_iff_lt_mul (field_width_pos q)).mpr
      rw [Nat.add_mul]
      omega
    omega
  · apply (Nat.le_div_iff_mul_le (field_width_pos q)).mpr
    omega

theorem encode_at {q B T : Nat} (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) (fallback : Assignment) (i : Fin T) (v : Nat)
    (lo : fieldBase q aux i.val≤v) (hi : v<fieldBase q aux i.val+FieldBits.width q) :
    encodeFields aux t x rows fallback v =
      FieldBits.encode (fieldBase q aux i.val) (FastRead.selected t x (rows i.castSucc)) fallback v := by
  unfold encodeFields
  have e := index_of (q:=q) (aux:=aux) i.val v lo hi
  have lower : aux≤v := by unfold fieldBase at lo; omega
  have h : aux≤v ∧ (v-aux)/FieldBits.width q<T := ⟨lower,e ▸ i.isLt⟩
  rw [dite_eq_left h]
  congr 2
  congr 1
  apply Fin.ext
  exact e

theorem encode_matches {q B T : Nat} (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) (fallback : Assignment) :
    FieldMatches (encodeFields aux t x rows fallback) aux t x rows := by
  intro i f
  have r := FieldBits.id_range (fieldBase q aux i.val) f
  rw [encode_at aux t x rows fallback i _ r.1 r.2]
  exact FieldBits.encode_matches _ _ _ f

theorem encode_outside {q B T : Nat} (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) (fallback : Assignment) (v : Nat)
    (h : v<aux ∨ aux+T*FieldBits.width q≤v) :
    encodeFields aux t x rows fallback v=fallback v := by
  unfold encodeFields
  apply dite_eq_right
  intro yes
  have k := (Nat.div_lt_iff_lt_mul (field_width_pos q)).mp yes.2
  omega

end PvsNP.CompactTrace
