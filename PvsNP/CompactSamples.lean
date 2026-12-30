import PvsNP.CompactTrace
import PvsNP.LinearSamples
import PvsNP.FastSamples
import PvsNP.GroupedSamples
import PvsNP.SynthesisSamples

/-!
Joint synthesis from a finite list of labelled words. Samples have
disjoint tape and trace blocks, with one shared table for all words.
A model supplies one deterministic control, not a separate control per word.
-/
set_option autoImplicit false
namespace PvsNP.CompactSamples
open CNF
open CircuitCNF (Assignment Model model_append)
open Window (Snapshot cut)
open TapeCNF (tapeWidth TapeMatches tapeId)
open RowCNF (rowBase Matches)
open SynthesisTable (Table)
open SymbolicTrace (eval_iff_chain)
open FastTrace (EdgeMatches auxBase)
open CompactTrace (traceFormula trace_correct FieldMatches fieldBase)
open SynthesisSamples (Sample certBase rowStart)

def auxStart (q : Nat) (s : Sample) (start : Nat) :=
  SynthesisSamples.nextBase q s start

def prefixBase (q : Nat) (s : Sample) (start : Nat) := FastSamples.nextBase q s start

def fieldStart (q : Nat) (s : Sample) (start : Nat) := LinearSamples.nextBase q s start

def nextBase (q : Nat) (s : Sample) (start : Nat) :=
  fieldStart q s start+s.time*FieldBits.width q

def sampleFormula {q : Nat} (hq : 0<q) (base start : Nat) (s : Sample) : Formula :=
  TapeCNF.tapeFormula s.time start ++ TapeCNF.fixed start (cut (B:=s.time) (load s.word)) ++
    TapeCNF.tapeFormula s.time (certBase s start) ++ TapeCNF.fixed (certBase s start) (cut (B:=s.time) (load [])) ++
    traceFormula hq s.time s.time base (rowStart s start) start (auxStart q s start) (prefixBase q s start) (fieldStart q s start) s.label

def Witness {q : Nat} (hq : 0<q) (a : Assignment) (t : Table q) (start : Nat) (s : Sample) : Prop :=
  TapeMatches a start (cut (B:=s.time) (load s.word)) ∧
  TapeMatches a (certBase s start) (cut (B:=s.time) (load [])) ∧
  ∃ rows : Fin (s.time+1) → Snapshot q s.time,
    (∀ i, Matches a (rowBase q s.time (rowStart s start) i.val) (rows i)) ∧
    LinearRows.RowsPrefixes a (prefixBase q s start) rows ∧
    EdgeMatches a (auxStart q s start) t (cut (load s.word)) rows ∧
    FieldMatches a (fieldStart q s start) t (cut (load s.word)) rows ∧
    TraceCNF.Chain (TrialNormal.machine hq (SynthesisTable.program t))
      (cut (load s.word)) (cut (load [])) rows ∧
    rows 0 = ⟨Window.initial (TrialNormal.machine hq (SynthesisTable.program t)) s.time,none⟩ ∧
    (rows (Fin.last s.time)).result = some s.label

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

theorem sample_sound {q base start : Nat} (hq : 0<q) {a : Assignment}
    {t : Table q} (hm : SynthesisTable.Matches a base t) (s : Sample)
    (h : Model a (sampleFormula hq base start s)) :
    (TrialNormal.machine hq (SynthesisTable.program t)).eval s.word [] s.time=some s.label := by
  obtain ⟨_,_,rows,_,_,_,_,chain,hi,hf⟩ := (sample_iff_witness hq hm s).mp h
  exact (eval_iff_chain _ _ _ _ _).mpr ⟨rows,chain,hi,hf⟩

theorem old_le_next (q : Nat) (s : Sample) (start : Nat) :
    LinearSamples.nextBase q s start ≤ nextBase q s start := by
  unfold nextBase fieldStart
  omega

theorem start_le_next (q : Nat) (s : Sample) (start : Nat) : start ≤ nextBase q s start :=
  Nat.le_trans (LinearSamples.start_le_next q s start) (old_le_next q s start)

theorem tape_prefix_room (q : Nat) (s : Sample) (start : Nat) :
    rowStart s start ≤ nextBase q s start :=
  Nat.le_trans (LinearSamples.tape_prefix_room q s start) (old_le_next q s start)

theorem row_range {q : Nat} (s : Sample) (start : Nat)
    (i : Fin (s.time+1)) (z : RowCNF.Slot q s.time) :
    start ≤ RowCNF.id (rowBase q s.time (rowStart s start) i.val) z ∧
    RowCNF.id (rowBase q s.time (rowStart s start) i.val) z < nextBase q s start := by
  have h := LinearSamples.row_range s start i z
  exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (old_le_next q s start)⟩

theorem aux_range {q : Nat} (s : Sample) (start : Nat) (i : Fin s.time) (v : Nat)
    (lo : auxBase q (auxStart q s start) i.val≤v)
    (hi : v<auxBase q (auxStart q s start) i.val+FastRead.width q) :
    start≤v ∧ v<nextBase q s start := by
  have h := LinearSamples.aux_range s start i v lo hi
  exact ⟨h.1,Nat.lt_of_lt_of_le h.2 (old_le_next q s start)⟩

theorem prefix_range (q : Nat) (s : Sample) (start : Nat) (i : Fin (s.time+1)) (h : Fin 3)
    (k : Fin (RowCNF.W s.time+1)) :
    let v := LinearOneHot.prefixId (LinearRows.fieldBase s.time
      (LinearRows.bankBase s.time (prefixBase q s start) i.val) h) k
    start≤v ∧ v<nextBase q s start := by
  have r := LinearSamples.prefix_range q s start i h k
  exact ⟨r.1,Nat.lt_of_lt_of_le r.2 (old_le_next q s start)⟩

theorem field_range {q : Nat} (s : Sample) (start : Nat) (i : Fin s.time)
    (f : GroupedUpdate.Field q) :
    let v := FieldBits.id (fieldBase q (fieldStart q s start) i.val) f
    start≤v ∧ v<nextBase q s start := by
  have r := FieldBits.id_range (fieldBase q (fieldStart q s start) i.val) f
  have low := LinearSamples.start_le_next q s start
  have up := Nat.mul_le_mul_right (FieldBits.width q) (show i.val+1≤s.time by omega)
  rw [Nat.add_mul] at up
  unfold fieldBase at r ⊢
  unfold nextBase fieldStart at *
  omega

/-- Truth of a sample is invariant under changes outside its block,
    provided the shared table has the same meaning. -/
theorem witness_transfer {q start : Nat} (hq : 0<q) {a b : Assignment}
    {t : Table q} (s : Sample) (eq : ∀ i, start≤i → i<nextBase q s start → b i=a i)
    (h : Witness hq a t start s) : Witness hq b t start s := by
  obtain ⟨hx,hw,rows,hm,hpre,he,hfields,chain,hi,hf⟩ := h
  refine ⟨?_,?_,rows,?_,?_,?_,?_,chain,hi,hf⟩
  · intro i z
    have r := TapeCNF.tapeId_bounds start i z
    have upper := tape_prefix_room q s start
    rw [eq _ r.1 (by unfold rowStart certBase at upper; omega)]
    exact hx i z
  · intro i z
    have r := TapeCNF.tapeId_bounds (certBase s start) i z
    have upper := tape_prefix_room q s start
    rw [eq _ (by unfold certBase at r ⊢; omega) (by unfold rowStart at upper; omega)]
    exact hw i z
  · intro i z
    have r := row_range s start i z
    rw [eq _ r.1 r.2]
    exact hm i z

  · intro i h k
    have r := prefix_range q s start i h k
    rw [eq _ r.1 r.2]
    exact hpre i h k
  · intro i
    obtain ⟨hi',hw',ha'⟩ := he i
    let k := auxBase q (auxStart q s start) i.val
    have w : 6≤FastRead.width q := by unfold FastRead.width; omega
    refine ⟨?_,?_,?_⟩
    · intro j
      have r := aux_range (q:=q) s start i (FastRead.inputId k j) (by unfold FastRead.inputId; omega)
        (by unfold FastRead.inputId; omega)
      rw [eq _ r.1 r.2]
      exact hi' j
    · intro j
      have r := aux_range (q:=q) s start i (FastRead.workId k j) (by unfold FastRead.workId; omega)
        (by unfold FastRead.workId; omega)
      rw [eq _ r.1 r.2]
      exact hw' j
    · intro j
      have r := aux_range (q:=q) s start i (FastRead.actionId k j) (by unfold FastRead.actionId; omega)
        (by unfold FastRead.actionId FastRead.width; omega)
      rw [eq _ r.1 r.2]
      exact ha' j

  · intro i f
    have r := field_range s start i f
    rw [eq _ r.1 r.2]
    exact hfields i f

/-- Extend the prefix assignment with a real computation. -/
theorem witness_complete {q start : Nat} (hq : 0<q) (a : Assignment)
    (t : Table q) (s : Sample)
    (h : (TrialNormal.machine hq (SynthesisTable.program t)).eval s.word [] s.time=some s.label) :
    ∃ b : Assignment, (∀ i, i<start → b i=a i) ∧ Witness hq b t start s := by
  obtain ⟨a',pre,oldWit⟩ := LinearSamples.witness_complete hq a t s h
  obtain ⟨hx,hw,rows,hm,hpre,he,chain,hi,hf⟩ := oldWit
  let b := CompactTrace.encodeFields (fieldStart q s start) t (cut (load s.word)) rows a'
  have before (v : Nat) (hv : v<fieldStart q s start) : b v=a' v :=
    CompactTrace.encode_outside _ _ _ _ _ _ (.inl hv)
  have low := LinearSamples.start_le_next q s start
  have oldWit : LinearSamples.Witness hq a' t start s := ⟨hx,hw,rows,hm,hpre,he,chain,hi,hf⟩
  obtain ⟨hx',hw',rows',hm',hpre',he',chain',hi',hf'⟩ :=
    LinearSamples.witness_transfer hq s (fun v _ hv => before v hv) oldWit
  have same : rows'=rows := by
    funext i
    apply RowCNF.matches_unique (hm' i)
    intro z
    rw [before _ (LinearSamples.row_range s start i z).2]
    exact hm i z
  subst rows'
  exact ⟨b,fun v hv => (before v (by unfold fieldStart; omega)).trans (pre v hv),
    hx',hw',rows,hm',hpre',he',CompactTrace.encode_matches _ _ _ _ _,chain',hi',hf'⟩

def samplesFormula {q : Nat} (hq : 0<q) (base start : Nat) : List Sample → Formula
  | [] => []
  | s::ss => sampleFormula hq base start s ++ samplesFormula hq base (nextBase q s start) ss

theorem samples_sound {q base start : Nat} (hq : 0<q) {a : Assignment}
    {t : Table q} (hm : SynthesisTable.Matches a base t) (ss : List Sample)
    (h : Model a (samplesFormula hq base start ss)) :
    ∀ s ∈ ss, (TrialNormal.machine hq (SynthesisTable.program t)).eval s.word [] s.time=some s.label := by
  induction ss generalizing start with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨hs,ht⟩ := (model_append _ _ _).mp h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact sample_sound hq hm _ hs
    · exact ih ht u hmem

theorem table_transfer {q base start : Nat} {a b : Assignment} {t : Table q}
    (room : base+SynthesisTable.width q≤start) (hm : SynthesisTable.Matches a base t)
    (eq : ∀ i, i<start → b i=a i) : SynthesisTable.Matches b base t := by
  intro s x d i
  rw [eq _ (Nat.lt_of_lt_of_le (SynthesisTable.id_bounds base s x d i).2 room)]
  exact hm s x d i

theorem samples_complete {q base start : Nat} (hq : 0<q) (a : Assignment)
    {t : Table q} (hm : SynthesisTable.Matches a base t)
    (room : base+SynthesisTable.width q≤start) (ss : List Sample)
    (h : ∀ s ∈ ss, (TrialNormal.machine hq (SynthesisTable.program t)).eval s.word [] s.time=some s.label) :
    ∃ b : Assignment, (∀ i, i<start → b i=a i) ∧
      SynthesisTable.Matches b base t ∧ Model b (samplesFormula hq base start ss) := by
  induction ss generalizing start a with
  | nil => exact ⟨a,fun _ _ => rfl,hm,by simp [samplesFormula,Model]⟩
  | cons s ss ih =>
    obtain ⟨a',pre,wit⟩ := witness_complete hq a t s (h s (by simp))
    have hm' := table_transfer room hm pre
    have room' := Nat.le_trans room (start_le_next q s start)
    obtain ⟨b,pre',mb,rest⟩ := ih a' hm' room' (fun u hu => h u (by simp [hu]))
    have wit' := witness_transfer hq s (fun i _ hi => pre' i hi) wit
    refine ⟨b,?_,mb,?_⟩
    · intro i hi
      exact (pre' i (Nat.lt_of_lt_of_le hi (start_le_next q s start))).trans (pre i hi)
    · exact (model_append _ _ _).mpr ⟨(sample_iff_witness hq mb s).mpr wit',rest⟩

def compile {q : Nat} (hq : 0<q) (ss : List Sample) : Formula :=
  SynthesisTable.tableFormula q 0 ++ samplesFormula hq 0 (SynthesisTable.width q) ss

/-- One finite CNF represents exactly every reduced program that passes
    every labelled sample within its individual time budget. -/
theorem compile_correct {q : Nat} (hq : 0<q) (ss : List Sample) :
    Satisfiable (compile hq ss) ↔
      ∃ p : TrialNormal.Program q, ∀ s ∈ ss,
        (TrialNormal.machine hq p).eval s.word [] s.time=some s.label := by
  constructor
  · rintro ⟨a,h⟩
    change Model a (compile hq ss) at h
    obtain ⟨ht,hs⟩ := (model_append _ _ _).mp h
    obtain ⟨t,hm⟩ := (SynthesisTable.table_correct _ _ _).mp ht
    exact ⟨SynthesisTable.program t,samples_sound hq hm ss hs⟩
  · rintro ⟨p,h⟩
    obtain ⟨t,rfl⟩ := SynthesisTable.program_surjective p
    let a := SynthesisTable.encode 0 t (fun _ => false)
    have hm : SynthesisTable.Matches a 0 t := SynthesisTable.encode_matches _ _ _
    obtain ⟨b,_,mb,hs⟩ := samples_complete (start:=SynthesisTable.width q) hq a hm (by simp) ss h
    exact ⟨b,(model_append _ _ _).mpr ⟨(SynthesisTable.table_correct _ _ _).mpr ⟨t,mb⟩,hs⟩⟩

/-- A certified unsatisfiable labelled sample implies a finite refutation
    of *every* deterministic machine in the resource level. -/
theorem unsat_implies_trial {r horizon : Nat} (hr : 0<r) (ss : List Sample)
    (valid : ∀ s ∈ ss, (r<s.word.length ∧ s.word.length≤horizon) ∧
      s.time=(budget r).atSize s.word.length ∧ (LanguageOfCNF s.word ↔ s.label=true))
    (unsat : ¬ Satisfiable (compile hr ss)) : CNFTrial r horizon := by
  apply TrialNormal.trial_of_sample r horizon hr (ss.map Sample.word)
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact (valid s hs).1
  · intro p
    apply Classical.byContradiction
    intro no
    apply unsat
    apply (compile_correct hr ss).mpr
    refine ⟨p,?_⟩
    intro s hs
    have good : CorrectAt (TrialNormal.machine hr p) (budget r) LanguageOfCNF s.word := by
      apply Classical.byContradiction
      intro bad
      exact no ⟨s.word,List.mem_map.mpr ⟨s,hs,rfl⟩,bad⟩
    obtain ⟨b,run,label⟩ := good
    have v := valid s hs
    have eq : b=s.label := by
      cases b <;> cases e : s.label <;> simp [e] at label v ⊢
      · exact label v.2.2
      · exact v.2.2 label
    rw [v.2.1,←eq]
    exact run

open SynthesisSamples (labelled allSamples allSamples_valid labelled_correct)

/-- This is an exact, executable symbolic alternative to finite enumeration
    of all candidate machines. The formula need not be practically small. -/
theorem trial_iff_unsat {r horizon : Nat} (hr : 0<r) :
    CNFTrial r horizon ↔ ¬ Satisfiable (compile hr (allSamples r horizon)) := by
  constructor
  · intro trial sat
    obtain ⟨p,hp⟩ := (compile_correct hr _).mp sat
    obtain ⟨x,hx,long,bad⟩ := (TrialNormal.trial_iff_reduced r horizon hr).mp trial p
      (TrialNormal.mem_programs p)
    have mem : labelled r x ∈ allSamples r horizon :=
      List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true long⟩,rfl⟩
    exact bad ⟨(labelled r x).label,hp _ mem,labelled_correct _ _⟩
  · exact unsat_implies_trial hr _ (allSamples_valid r horizon)

/-- The new layout changes only the existential representation, never
    the set of programs fitting the labelled words. -/
theorem compile_equivalent {q : Nat} (hq : 0<q) (ss : List Sample) :
    Satisfiable (compile hq ss) ↔ Satisfiable (LinearSamples.compile hq ss) :=
  (compile_correct hq ss).trans (LinearSamples.compile_correct hq ss).symm

end PvsNP.CompactSamples
