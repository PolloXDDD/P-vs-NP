import PvsNP.GroupedTrace
import PvsNP.FastSamples

/-! Pointwise model equivalence reuses the verified auxiliary layout. -/
set_option autoImplicit false
namespace PvsNP.GroupedSamples
open CNF
open CircuitCNF (Assignment Model model_append)
open Window (Snapshot cut)
open TapeCNF (TapeMatches)
open SynthesisTable (Table)
open SynthesisSamples (Sample certBase rowStart)
open FastSamples (auxStart nextBase Witness)
open GroupedTrace (traceFormula trace_correct)

def sampleFormula {q : Nat} (hq : 0<q) (base start : Nat) (s : Sample) : Formula :=
  TapeCNF.tapeFormula s.time start ++ TapeCNF.fixed start (cut (B:=s.time) (load s.word)) ++
    TapeCNF.tapeFormula s.time (certBase s start) ++ TapeCNF.fixed (certBase s start) (cut (B:=s.time) (load [])) ++
    traceFormula hq s.time s.time base (rowStart s start) start (auxStart q s start) s.label

theorem sample_iff_witness {q base start : Nat} (hq : 0<q) {a : Assignment}
    {t : Table q} (hm : SynthesisTable.Matches a base t) (s : Sample) :
    Model a (sampleFormula hq base start s) ↔ Witness hq a t start s := by
  simp only [sampleFormula,model_append,Witness]
  constructor
  · rintro ⟨⟨⟨⟨ix,fx⟩,iw⟩,fw⟩,tr⟩
    obtain ⟨x,hx⟩ := (TapeCNF.tape_correct _ _ _).mp ix
    obtain ⟨w,hw⟩ := (TapeCNF.tape_correct _ _ _).mp iw
    rw [(TapeCNF.fixed_correct hx).mp fx] at hx
    rw [(TapeCNF.fixed_correct hw).mp fw] at hw
    exact ⟨hx,hw,(trace_correct (w:=cut (load [])) hq hm hx _).mp tr⟩
  · rintro ⟨hx,hw,hr⟩
    exact ⟨⟨⟨⟨(TapeCNF.tape_correct _ _ _).mpr ⟨_,hx⟩,
      (TapeCNF.fixed_correct hx).mpr rfl⟩,(TapeCNF.tape_correct _ _ _).mpr ⟨_,hw⟩⟩,
      (TapeCNF.fixed_correct hw).mpr rfl⟩,(trace_correct (w:=cut (load [])) hq hm hx _).mpr hr⟩

def samplesFormula {q : Nat} (hq : 0<q) (base start : Nat) : List Sample → Formula
  | [] => []
  | s::ss => sampleFormula hq base start s ++ samplesFormula hq base (nextBase q s start) ss

theorem sample_equivalent {q base start : Nat} (hq : 0<q) {a : Assignment}
    {t : Table q} (hm : SynthesisTable.Matches a base t) (s : Sample) :
    Model a (sampleFormula hq base start s) ↔ Model a (FastSamples.sampleFormula hq base start s) :=
  (sample_iff_witness hq hm s).trans (FastSamples.sample_iff_witness hq hm s).symm

theorem samples_equivalent {q base start : Nat} (hq : 0<q) {a : Assignment}
    {t : Table q} (hm : SynthesisTable.Matches a base t) (ss : List Sample) :
    Model a (samplesFormula hq base start ss) ↔ Model a (FastSamples.samplesFormula hq base start ss) := by
  induction ss generalizing start with
  | nil => rfl
  | cons s ss ih =>
    simp only [samplesFormula,FastSamples.samplesFormula,model_append]
    exact and_congr (sample_equivalent hq hm s) ih

def compile {q : Nat} (hq : 0<q) (ss : List Sample) : Formula :=
  SynthesisTable.tableFormula q 0 ++ samplesFormula hq 0 (SynthesisTable.width q) ss

theorem model_equivalent {q : Nat} (hq : 0<q) (ss : List Sample) (a : Assignment) :
    Model a (compile hq ss) ↔ Model a (FastSamples.compile hq ss) := by
  simp only [compile,FastSamples.compile,model_append]
  constructor <;> rintro ⟨ht,hs⟩ <;> refine ⟨ht,?_⟩
  · obtain ⟨t,hm⟩ := (SynthesisTable.table_correct _ _ _).mp ht
    exact (samples_equivalent hq hm ss).mp hs
  · obtain ⟨t,hm⟩ := (SynthesisTable.table_correct _ _ _).mp ht
    exact (samples_equivalent hq hm ss).mpr hs

theorem compile_equivalent {q : Nat} (hq : 0<q) (ss : List Sample) :
    Satisfiable (compile hq ss) ↔ Satisfiable (FastSamples.compile hq ss) :=
  ⟨fun ⟨a,h⟩ => ⟨a,(model_equivalent hq ss a).mp h⟩,
   fun ⟨a,h⟩ => ⟨a,(model_equivalent hq ss a).mpr h⟩⟩

theorem compile_correct {q : Nat} (hq : 0<q) (ss : List Sample) :
    Satisfiable (compile hq ss) ↔
      ∃ p : TrialNormal.Program q, ∀ s ∈ ss,
        (TrialNormal.machine hq p).eval s.word [] s.time=some s.label :=
  (compile_equivalent hq ss).trans (FastSamples.compile_correct hq ss)

theorem unsat_implies_trial {r horizon : Nat} (hr : 0<r) (ss : List Sample)
    (valid : ∀ s ∈ ss, (r<s.word.length ∧ s.word.length≤horizon) ∧
      s.time=(budget r).atSize s.word.length ∧ (LanguageOfCNF s.word ↔ s.label=true))
    (unsat : ¬ Satisfiable (compile hr ss)) : CNFTrial r horizon :=
  FastSamples.unsat_implies_trial hr ss valid (fun sat => unsat ((compile_equivalent hr ss).mpr sat))

theorem trial_iff_unsat {r horizon : Nat} (hr : 0<r) :
    CNFTrial r horizon ↔ ¬ Satisfiable (compile hr (SynthesisSamples.allSamples r horizon)) :=
  (FastSamples.trial_iff_unsat hr).trans (not_congr (compile_equivalent hr _).symm)

end PvsNP.GroupedSamples
