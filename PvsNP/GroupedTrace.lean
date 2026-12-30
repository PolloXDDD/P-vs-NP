import PvsNP.GroupedUpdate
import PvsNP.FastTrace

/-! The grouped transition formula uses exactly the existing fast layout. -/
set_option autoImplicit false
namespace PvsNP.GroupedTrace
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (Selected model_flatMap)
open Window (Row Snapshot)
open RowCNF (rowBase Matches)
open TapeCNF (TapeMatches)
open SynthesisTable (Table)
open FastTrace (auxBase EdgeMatches)
def edgesFormula (q B T base start xb aux : Nat) : Formula :=
  (List.finRange T).flatMap fun i =>
    GroupedUpdate.formula q B (auxBase q aux i.val) base
      (rowBase q B start i.val) (rowBase q B start (i.val+1)) xb

def traceFormula {q : Nat} (hq : 0<q) (B T base start xb aux : Nat) (b : Bool) : Formula :=
  TraceCNF.rowsFormula q B T start ++ edgesFormula q B T base start xb aux ++
    TraceCNF.fixedSnapshot (rowBase q B start 0) ⟨Window.initial (SymbolicTrace.initialMachine hq) B,none⟩ ++
    SymbolicTrace.outputFormula q B (rowBase q B start T) b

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
    have e (i : Fin T) := (GroupedUpdate.formula_correct (w:=w) hq (matchRow i.castSucc) (matchRow i.succ) hx hm).mp (he i (by simp))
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
      exact (GroupedUpdate.formula_correct hq (hr i.castSucc) (hr i.succ) hx hm).mpr ⟨h₁,h₂,h₃,hc i⟩
    · exact (TraceCNF.fixedSnapshot_correct (hr 0)).mpr hi
    · exact (SymbolicTrace.output_correct (hr (Fin.last T)) b).mpr hf

theorem trace_equivalent {q B T base start xb aux : Nat} (hq : 0<q)
    {a : Assignment} {t : Table q} {x w : Row B}
    (hm : SynthesisTable.Matches a base t) (hx : TapeMatches a xb x) (b : Bool) :
    Model a (traceFormula hq B T base start xb aux b) ↔
      Model a (FastTrace.traceFormula hq B T base start xb aux b) :=
  (trace_correct (w:=w) hq hm hx b).trans (FastTrace.trace_correct (w:=w) hq hm hx b).symm

end PvsNP.GroupedTrace
