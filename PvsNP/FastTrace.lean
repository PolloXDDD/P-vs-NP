import PvsNP.FastUpdate
import PvsNP.SymbolicTrace

/-!
A time-indexed bank of disjoint lookup registers. All other variables
remain in the original tape, rows and shared table blocks.
-/
set_option autoImplicit false
namespace PvsNP.FastTrace
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (Selected model_flatMap)
open Window (Row Snapshot)
open RowCNF (rowBase Matches)
open TapeCNF (TapeMatches)
open SynthesisTable (Table)
open FastRead (inputId workId actionId selected width)

def auxBase (q start i : Nat) := start+i*width q

def edgesFormula (q B T base start xb aux : Nat) : Formula :=
  (List.finRange T).flatMap fun i =>
    FastUpdate.formula q B (auxBase q aux i.val) base
      (rowBase q B start i.val) (rowBase q B start (i.val+1)) xb

def traceFormula {q : Nat} (hq : 0<q) (B T base start xb aux : Nat) (b : Bool) : Formula :=
  TraceCNF.rowsFormula q B T start ++ edgesFormula q B T base start xb aux ++
    TraceCNF.fixedSnapshot (rowBase q B start 0) ⟨Window.initial (SymbolicTrace.initialMachine hq) B,none⟩ ++
    SymbolicTrace.outputFormula q B (rowBase q B start T) b

def EdgeMatches {q B T : Nat} (a : Assignment) (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) : Prop :=
  ∀ i : Fin T,
    Selected a (inputId (auxBase q aux i.val)) (RowCNF.symbolIndex (x (rows i.castSucc).frame.input)) ∧
    Selected a (workId (auxBase q aux i.val))
      (RowCNF.symbolIndex ((rows i.castSucc).frame.work (rows i.castSucc).frame.head)) ∧
    Selected a (actionId (auxBase q aux i.val)) (selected t x (rows i.castSucc))

theorem trace_correct {q B T base start xb aux : Nat} (hq : 0<q)
    {a : Assignment} {t : Table q} {x w : Row B}
    (hm : SynthesisTable.Matches a base t) (hx : TapeMatches a xb x) (b : Bool) :
    Model a (traceFormula hq B T base start xb aux b) ↔
      ∃ rows : Fin (T+1) → Snapshot q B,
        (∀ i, Matches a (rowBase q B start i.val) (rows i)) ∧ EdgeMatches a aux t x rows ∧
        TraceCNF.Chain (TrialNormal.machine hq (SynthesisTable.program t)) x w rows ∧
        rows 0=⟨Window.initial (TrialNormal.machine hq (SynthesisTable.program t)) B,none⟩ ∧
        (rows (Fin.last T)).result=some b := by
  simp only [traceFormula,model_append,TraceCNF.rowsFormula,edgesFormula,model_flatMap]
  constructor
  · rintro ⟨⟨⟨hr,he⟩,hi⟩,hf⟩
    classical
    have choose (i : Fin (T+1)) := (RowCNF.row_correct _ _ _ _).mp (hr i (by simp))
    let rows : Fin (T+1) → Snapshot q B := fun i => Classical.choose (choose i)
    have matchRow (i : Fin (T+1)) : Matches a (rowBase q B start i.val) (rows i) :=
      Classical.choose_spec (choose i)
    have e (i : Fin T) := (FastUpdate.formula_correct (w:=w) hq (matchRow i.castSucc) (matchRow i.succ) hx hm).mp (he i (by simp))
    refine ⟨rows,matchRow,?_,?_,?_,?_⟩
    · intro i
      obtain ⟨h₁,h₂,h₃,_⟩ := e i
      exact ⟨h₁,h₂,h₃⟩
    · intro i
      exact (e i).2.2.2
    · exact (TraceCNF.fixedSnapshot_correct (matchRow 0)).mp hi
    · exact (SymbolicTrace.output_correct (matchRow (Fin.last T)) b).mp hf
  · rintro ⟨rows,hr,he,hc,hi,hf⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i _
      exact (RowCNF.row_correct _ _ _ _).mpr ⟨rows i,hr i⟩
    · intro i _
      obtain ⟨h₁,h₂,h₃⟩ := he i
      exact (FastUpdate.formula_correct hq (hr i.castSucc) (hr i.succ) hx hm).mpr ⟨h₁,h₂,h₃,hc i⟩
    · exact (TraceCNF.fixedSnapshot_correct (hr 0)).mpr hi
    · exact (SymbolicTrace.output_correct (hr (Fin.last T)) b).mpr hf

/-- Index arithmetic selects exactly one local auxiliary block. -/
def encodeEdges {q B T : Nat} (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) (fallback : Assignment) : Assignment :=
  fun v =>
    let k := (v-aux)/width q
    if h : aux≤v ∧ k<T then
      FastRead.encode (auxBase q aux k) t x (rows (Fin.castSucc ⟨k,h.2⟩)) fallback v
    else fallback v

theorem width_pos (q : Nat) : 0<width q := by simp [width,SynthesisTable.actionCount]; omega

theorem index_of {q aux : Nat} (i v : Nat)
    (lo : auxBase q aux i≤v) (hi : v<auxBase q aux i+width q) :
    (v-aux)/width q=i := by
  unfold auxBase at lo hi
  apply Nat.le_antisymm
  · have h : (v-aux)/width q < i+1 := by
      apply (Nat.div_lt_iff_lt_mul (width_pos q)).mpr
      rw [Nat.add_mul]
      omega
    omega
  · apply (Nat.le_div_iff_mul_le (width_pos q)).mpr
    omega

theorem encode_at {q B T : Nat} (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) (fallback : Assignment) (i : Fin T) (v : Nat)
    (lo : auxBase q aux i.val≤v) (hi : v<auxBase q aux i.val+width q) :
    encodeEdges aux t x rows fallback v =
      FastRead.encode (auxBase q aux i.val) t x (rows i.castSucc) fallback v := by
  unfold encodeEdges
  have e := index_of (q:=q) (aux:=aux) i.val v lo hi
  have lower : aux≤v := by unfold auxBase at lo; omega
  have h : aux≤v ∧ (v-aux)/width q<T := ⟨lower,e ▸ i.isLt⟩
  rw [dite_eq_left h]
  congr 2
  apply Fin.ext
  exact e

theorem encode_matches {q B T : Nat} (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) (fallback : Assignment) :
    EdgeMatches (encodeEdges aux t x rows fallback) aux t x rows := by
  intro i
  let k := auxBase q aux i.val
  have w : 6≤width q := by unfold width; omega
  refine ⟨?_,?_,?_⟩
  · intro j
    have lo : k≤inputId k j := by unfold inputId; omega
    have hi : inputId k j<k+width q := by unfold inputId; omega
    rw [encode_at aux t x rows fallback i _ lo hi]
    exact FastRead.encode_input k t x (rows i.castSucc) fallback j
  · intro j
    have lo : k≤workId k j := by unfold workId; omega
    have hi : workId k j<k+width q := by unfold workId; omega
    rw [encode_at aux t x rows fallback i _ lo hi]
    exact FastRead.encode_work k t x (rows i.castSucc) fallback j
  · intro j
    have lo : k≤actionId k j := by unfold actionId; omega
    have hi : actionId k j<k+width q := by unfold actionId width; omega
    rw [encode_at aux t x rows fallback i _ lo hi]
    exact FastRead.encode_action k t x (rows i.castSucc) fallback j

theorem encode_outside {q B T : Nat} (aux : Nat) (t : Table q) (x : Row B)
    (rows : Fin (T+1) → Snapshot q B) (fallback : Assignment) (v : Nat)
    (h : v<aux ∨ aux+T*width q≤v) :
    encodeEdges aux t x rows fallback v=fallback v := by
  unfold encodeEdges
  apply dite_eq_right
  intro yes
  have k := (Nat.div_lt_iff_lt_mul (width_pos q)).mp yes.2
  omega

end PvsNP.FastTrace
