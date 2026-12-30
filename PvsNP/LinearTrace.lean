import PvsNP.GroupedTrace
import PvsNP.GroupedUpdate
import PvsNP.LinearRows
import PvsNP.FastTrace

/-! Use linear head validity with the verified grouped edge constraints. -/
set_option autoImplicit false
namespace PvsNP.LinearTrace
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (Selected model_flatMap)
open Window (Row Snapshot)
open RowCNF (rowBase Matches)
open TapeCNF (TapeMatches)
open SynthesisTable (Table)
open FastTrace (auxBase EdgeMatches)
def traceFormula {q : Nat} (hq : 0<q) (B T base start xb aux prefixBase : Nat) (b : Bool) : Formula :=
  LinearRows.rowsFormula q B T start prefixBase ++ GroupedTrace.edgesFormula q B T base start xb aux ++
    TraceCNF.fixedSnapshot (rowBase q B start 0) ⟨Window.initial (SymbolicTrace.initialMachine hq) B,none⟩ ++
    SymbolicTrace.outputFormula q B (rowBase q B start T) b

theorem trace_correct {q B T base start xb aux prefixBase : Nat} (hq : 0<q)
    {a : Assignment} {t : Table q} {x w : Row B}
    (hm : SynthesisTable.Matches a base t) (hx : TapeMatches a xb x) (b : Bool) :
    Model a (traceFormula hq B T base start xb aux prefixBase b) ↔
      ∃ rows : Fin (T+1) → Snapshot q B,
        (∀ i, Matches a (rowBase q B start i.val) (rows i)) ∧ LinearRows.RowsPrefixes a prefixBase rows ∧ EdgeMatches a aux t x rows ∧
        TraceCNF.Chain (TrialNormal.machine hq (SynthesisTable.program t)) x w rows ∧
        rows 0=⟨Window.initial (TrialNormal.machine hq (SynthesisTable.program t)) B,none⟩ ∧
        (rows (Fin.last T)).result=some b := by
  simp only [traceFormula,model_append,LinearRows.rowsFormula,GroupedTrace.edgesFormula,model_flatMap]
  constructor
  · rintro ⟨⟨⟨hr,he⟩,hi⟩,hf⟩
    classical
    have choose (i : Fin (T+1)) := (LinearRows.row_correct _ _ _ _ _).mp (hr i (by simp))
    let rows : Fin (T+1) → Snapshot q B := fun i => Classical.choose (choose i)
    have matchRow (i : Fin (T+1)) : Matches a (rowBase q B start i.val) (rows i) :=
      (Classical.choose_spec (choose i)).1
    have pre : LinearRows.RowsPrefixes a prefixBase rows := fun i => (Classical.choose_spec (choose i)).2
    have e (i : Fin T) := (GroupedUpdate.formula_correct (w:=w) hq (matchRow i.castSucc) (matchRow i.succ) hx hm).mp (he i (by simp))
    refine ⟨rows,matchRow,pre,?_,?_,?_,?_⟩
    · intro i
      obtain ⟨h₁,h₂,h₃,_⟩ := e i
      exact ⟨h₁,h₂,h₃⟩
    · intro i
      exact (e i).2.2.2
    · exact (TraceCNF.fixedSnapshot_correct (matchRow 0)).mp hi
    · exact (SymbolicTrace.output_correct (matchRow (Fin.last T)) b).mp hf
  · rintro ⟨rows,hr,hpre,he,hc,hi,hf⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i _
      exact (LinearRows.row_correct _ _ _ _ _).mpr ⟨rows i,hr i,hpre i⟩
    · intro i _
      obtain ⟨h₁,h₂,h₃⟩ := he i
      exact (GroupedUpdate.formula_correct hq (hr i.castSucc) (hr i.succ) hx hm).mpr ⟨h₁,h₂,h₃,hc i⟩
    · exact (TraceCNF.fixedSnapshot_correct (hr 0)).mpr hi
    · exact (SymbolicTrace.output_correct (hr (Fin.last T)) b).mpr hf

end PvsNP.LinearTrace
