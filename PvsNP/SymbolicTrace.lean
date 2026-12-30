import PvsNP.SymbolicStep
import PvsNP.TraceCNF

/-!
A finite computation with an unknown, globally shared transition table.
Both accepting and rejecting output labels are encoded, including
the requirement that the machine actually halt by the given clock.
-/
set_option autoImplicit false
namespace PvsNP.SymbolicTrace
open CNF
open CircuitCNF (Assignment Model model_append)
open Window (Row Snapshot)
open RowCNF (Matches rowBase Slot bitAt)
open TraceCNF (Chain rowsFormula fixedSnapshot)
open TapeCNF (TapeMatches)
open SynthesisTable (Table)

def outputFormula (q B base : Nat) (b : Bool) : Formula :=
  [[⟨RowCNF.id base (.result (RowCNF.symbolIndex (some b)) : Slot q B),true⟩]]

theorem output_correct {q B base : Nat} {a : Assignment} {s : Snapshot q B}
    (hs : Matches a base s) (b : Bool) :
    Model a (outputFormula q B base b) ↔ s.result=some b := by
  have h := StepCNF.positive_correct hs (.result (RowCNF.symbolIndex (some b)))
  change (a (RowCNF.id base (.result (RowCNF.symbolIndex (some b)) : Slot q B))=true ↔
    bitAt s (.result (RowCNF.symbolIndex (some b))) = true) at h
  simp only [outputFormula,Clauses.model_single,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_left,Clauses.Holds]
  rw [h]
  simp only [bitAt,decide_eq_true_eq]
  exact ⟨fun e => (StepCNF.symbolIndex_inj e).symm,fun e => congrArg RowCNF.symbolIndex e.symm⟩

def edgesFormula (q B T base start xb wb : Nat) : Formula :=
  (List.finRange T).flatMap (fun i =>
    SymbolicStep.stepFormula q B base (rowBase q B start i.val)
      (rowBase q B start (i.val+1)) xb wb)

/-- The initial snapshot does not depend on any table entries. -/
abbrev initialMachine {q : Nat} (hq : 0<q) : Machine :=
  TrialNormal.machine hq (fun _ _ _ => .halt false)

def traceFormula {q : Nat} (hq : 0<q) (B T base start xb wb : Nat) (b : Bool) : Formula :=
  rowsFormula q B T start ++ edgesFormula q B T base start xb wb ++
    fixedSnapshot (rowBase q B start 0) ⟨Window.initial (initialMachine hq) B,none⟩ ++
    outputFormula q B (rowBase q B start T) b

theorem trace_correct {q B T base start xb wb : Nat} (hq : 0<q)
    {a : Assignment} {t : Table q} {x w : Row B}
    (hm : SynthesisTable.Matches a base t) (hx : TapeMatches a xb x) (hw : TapeMatches a wb w)
    (b : Bool) :
    Model a (traceFormula hq B T base start xb wb b) ↔
      ∃ rows : Fin (T+1) → Snapshot q B,
        (∀ i, Matches a (rowBase q B start i.val) (rows i)) ∧
        Chain (TrialNormal.machine hq (SynthesisTable.program t)) x w rows ∧
        rows 0 = ⟨Window.initial (TrialNormal.machine hq (SynthesisTable.program t)) B,none⟩ ∧
        (rows (Fin.last T)).result=some b := by
  simp only [traceFormula,model_append,rowsFormula,edgesFormula,Clauses.model_flatMap]
  constructor
  · rintro ⟨⟨⟨hr,he⟩,hi⟩,hf⟩
    classical
    have choose (i : Fin (T+1)) := (RowCNF.row_correct _ _ _ _).mp (hr i (by simp))
    let rows : Fin (T+1) → Snapshot q B := fun i => Classical.choose (choose i)
    have matchRow (i : Fin (T+1)) : Matches a (rowBase q B start i.val) (rows i) :=
      Classical.choose_spec (choose i)
    refine ⟨rows,matchRow,?_,?_,?_⟩
    · intro i
      exact (SymbolicStep.step_correct hq hm (matchRow i.castSucc) (matchRow i.succ) hx hw).mp (he i (by simp))
    · exact (TraceCNF.fixedSnapshot_correct (matchRow 0)).mp hi
    · exact (output_correct (matchRow (Fin.last T)) b).mp hf
  · rintro ⟨rows,hmr,hchain,hi,hf⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i _
      exact (RowCNF.row_correct _ _ _ _).mpr ⟨rows i,hmr i⟩
    · intro i _
      exact (SymbolicStep.step_correct hq hm (hmr i.castSucc) (hmr i.succ) hx hw).mpr (hchain i)
    · exact (TraceCNF.fixedSnapshot_correct (hmr 0)).mpr hi
    · exact (output_correct (hmr (Fin.last T)) b).mpr hf

/-- The original finite-window trace theorem also handles rejecting outputs. -/
theorem eval_iff_path (m : Machine) (x w : Bits) (n : Nat) (b : Bool) :
    m.eval x w n = some b ↔
      ∃ (tr : List (Snapshot m.q n)) (last : Snapshot m.q n),
        tr.head? = some ⟨Window.initial m n,none⟩ ∧ tr.length = n+1 ∧
        Window.Path m (Window.cut (load x)) (Window.cut (load w)) tr ∧
        tr.getLast? = some last ∧ last.result = some b := by
  obtain ⟨tr,last,htr,hlen,hlast,hr⟩ := Window.trace_exact m x w n n (Nat.le_refl _)
  constructor
  · intro yes
    have path := (Window.trace_iff_path m _ _ _ _ _).mp htr
    exact ⟨tr,last,path.1,hlen,path.2.2,hlast,hr.trans yes⟩
  · rintro ⟨tr',last',head,len,path,hlast',yes⟩
    have hx := (Window.trace_iff_path m _ _ _ _ _).mpr ⟨head,len,path⟩
    have eq : tr = tr' := Option.some.inj (htr.symm.trans hx)
    have eql : last = last' := Option.some.inj (hlast.symm.trans (eq ▸ hlast'))
    exact hr.symm.trans (eql ▸ yes)

theorem eval_iff_chain (m : Machine) (x w : Bits) (T : Nat) (b : Bool) :
    m.eval x w T=some b ↔
      ∃ rows : Fin (T+1) → Snapshot m.q T,
        Chain m (Window.cut (load x)) (Window.cut (load w)) rows ∧
        rows 0=⟨Window.initial m T,none⟩ ∧ (rows (Fin.last T)).result=some b := by
  rw [eval_iff_path]
  constructor
  · rintro ⟨tr,last,head,len,path,hl,ha⟩
    let rows : Fin (T+1) → Snapshot m.q T := fun i => tr[i.val]'(by have := i.isLt; omega)
    have eq : List.ofFn rows=tr := by
      apply List.ext_getElem (by simp [len])
      intro i hi hj
      rw [List.getElem_ofFn]
    refine ⟨rows,(TraceCNF.chain_ofFn m _ _ _).mpr (eq ▸ path),?_,?_⟩
    · rw [←eq,TraceCNF.ofFn_head] at head
      exact Option.some.inj head
    · rw [←eq,TraceCNF.ofFn_last] at hl
      rw [Option.some.inj hl,ha]
  · rintro ⟨rows,h,hi,ha⟩
    exact ⟨List.ofFn rows,rows (Fin.last T),by rw [TraceCNF.ofFn_head,hi],by simp,
      (TraceCNF.chain_ofFn m _ _ _).mp h,TraceCNF.ofFn_last rows,ha⟩

end PvsNP.SymbolicTrace
