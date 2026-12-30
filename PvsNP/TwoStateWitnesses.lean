import PvsNP.GroupedSamples
import PvsNP.FastLabels

/-!
Candidate tables obtained during counterexample-guided synthesis.
The claims use the full resource clock, not the shorter synthesis cap.
The tables pass their samples but fail on an explicit additional input.
-/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PvsNP.TwoStateWitnesses
open SynthesisSamples

def table (entries : List Nat) : SynthesisTable.Table 2 :=
  fun st x d => ⟨entries[SynthesisTable.entry st x d]?.getD 0 % 56,
    Nat.mod_lt _ (by decide)⟩

def candidate₁ := table [53,0,45,44,0,53,2,0,0,0,0,55,55,27,1,44,0,0]
def candidate₂ := table [35,22,52,53,5,34,24,0,22,1,48,0,42,52,26,0,0,19]
def candidate₃ := table [0,42,1,0,0,0,55,39,0,0,11,0,54,39,45,51,52,12]

def result (t : SynthesisTable.Table 2) (x : Bits) : Option Bool :=
  (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program t)).eval x [] ((budget 2).atSize x.length)

theorem first_passes_positive : result candidate₁ [true,false,false,false,false]=some true := by decide
theorem first_passes_negative : result candidate₁ [true,false,false]=some false := by decide
theorem first_counterexample : result candidate₁ [false,false,false,false,false]=some true := by decide
theorem second_passes_positive : result candidate₂ [true,false,false,false,false]=some true := by decide
theorem second_passes_negative : result candidate₂ [true,false,false]=some false := by decide
theorem second_passes_added : result candidate₂ [false,false,false,false,false]=some false := by decide
theorem second_counterexample : result candidate₂ [false,false,false]=some true := by decide

theorem third_passes_positive : result candidate₃ [true,false,false,false,false]=some true := by decide
theorem third_passes_negative : result candidate₃ [true,false,false]=some false := by decide
theorem third_passes_added : result candidate₃ [false,false,false,false,false]=some false := by decide
theorem third_passes_short_blank : result candidate₃ [false,false,false]=some false := by decide
theorem third_passes_medium_blank : result candidate₃ [false,false,false,false]=some false := by decide
theorem third_passes_second_positive : result candidate₃ [true,true,false,false,false]=some true := by decide
theorem third_counterexample : result candidate₃ [true,false,false,false]=some true := by decide

theorem positive_label : (labelled 2 [true,false,false,false,false]).label=true := by decide
theorem negative_label : (labelled 2 [true,false,false]).label=false := by decide
theorem added_label : (labelled 2 [false,false,false,false,false]).label=false := by decide
theorem next_label : (labelled 2 [false,false,false]).label=false := by decide

theorem third_counterexample_label : (labelled 2 [true,false,false,false]).label=false := by decide

theorem false_positive_refutes (t : SynthesisTable.Table 2) (x : Bits)
    (answer : result t x=some true) (label : (labelled 2 x).label=false) :
    ¬ CorrectAt (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program t))
      (budget 2) CNF.LanguageOfCNF x := by
  intro h
  obtain ⟨b,eval,ok⟩ := h
  have eq : b=true := Option.some.inj (eval.symm.trans answer)
  have sat := ok.mpr eq
  have checked := (labelled_correct 2 x).mp sat
  rw [label] at checked
  contradiction

theorem candidate₁_refuted : ¬ CorrectAt
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program candidate₁))
    (budget 2) CNF.LanguageOfCNF [false,false,false,false,false] :=
  false_positive_refutes _ _ first_counterexample added_label

theorem candidate₂_refuted : ¬ CorrectAt
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program candidate₂))
    (budget 2) CNF.LanguageOfCNF [false,false,false] :=
  false_positive_refutes _ _ second_counterexample next_label

theorem candidate₃_refuted : ¬ CorrectAt
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program candidate₃))
    (budget 2) CNF.LanguageOfCNF [true,false,false,false] :=
  false_positive_refutes _ _ third_counterexample third_counterexample_label

/-- This table was extracted from the actual resource-clock formula
    (72 and 32 transitions), not the twelve-transition cap. -/
def candidate₄ := table [0,0,0,0,0,0,55,0,0,0,0,0,54,39,45,53,52,1]

theorem fourth_passes_positive : result candidate₄ [true,false,false,false,false]=some true := by decide
theorem fourth_passes_negative : result candidate₄ [true,false,false]=some false := by decide
theorem fourth_counterexample : result candidate₄ [true,false,false,false]=some true := by decide

theorem candidate₄_refuted : ¬ CorrectAt
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program candidate₄))
    (budget 2) CNF.LanguageOfCNF [true,false,false,false] :=
  false_positive_refutes _ _ fourth_counterexample third_counterexample_label

def candidate₅ := table [51,55,51,1,53,40,45,30,20,23,55,48,28,18,0,55,21,55]

theorem fifth_passes_positive : result candidate₅ [true,false,false,false,false]=some true := by decide
theorem fifth_passes_negative : result candidate₅ [true,false,false]=some false := by decide
theorem fifth_passes_added : result candidate₅ [true,false,false,false]=some false := by decide
theorem fifth_counterexample : result candidate₅ [false,false,false]=some true := by decide

theorem candidate₅_refuted : ¬ CorrectAt
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program candidate₅))
    (budget 2) CNF.LanguageOfCNF [false,false,false] :=
  false_positive_refutes _ _ fifth_counterexample next_label

/-- A heuristic search found a control fitting every word of length
    three through five. The following finite check is a kernel proof,
    independent of the heuristic search. -/
def throughFive := table [53,9,50,19,54,18,53,5,0,46,0,41,28,6,1,44,3,8]

def passes (t : SynthesisTable.Table 2) (s : Sample) : Bool :=
  result t s.word == some s.label

#guard (CNF.fastSamples 2 5).length == 56
#guard (CNF.fastSamples 2 5).all (passes throughFive)

theorem throughFive_check : (allSamples 2 5).all (passes throughFive) = true := by
  rw [← CNF.fastSamples_eq]
  decide

theorem throughFive_fits (s : Sample) (hs : s ∈ allSamples 2 5) :
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program throughFive)).eval s.word [] s.time=some s.label := by
  have h := List.all_eq_true.mp throughFive_check s hs
  have ht := (allSamples_valid 2 5 s hs).2.1
  rw [ht]
  exact beq_iff_eq.mp h

theorem not_trial_five : ¬ CNF.CNFTrial 2 5 := by
  intro trial
  have unsat := (GroupedSamples.trial_iff_unsat (r:=2) (horizon:=5) (by decide)).mp trial
  exact unsat ((GroupedSamples.compile_correct (q:=2) (by decide) _).mpr
    ⟨SynthesisTable.program throughFive,throughFive_fits⟩)

theorem not_trial_at_most_five {horizon : Nat} (le : horizon≤5) : ¬ CNF.CNFTrial 2 horizon :=
  fun h => not_trial_five (CNF.cnfTrial_up h le)

/-- A second control extends the exact finite witness to length six. -/
def throughSix := table [0,3,37,19,44,18,53,4,0,1,37,14,28,45,23,28,16,2]

#guard (CNF.fastSamples 2 6).length == 120
#guard (CNF.fastSamples 2 6).all (passes throughSix)

theorem throughSix_check : (allSamples 2 6).all (passes throughSix) = true := by
  rw [← CNF.fastSamples_eq]
  decide

theorem throughSix_fits (s : Sample) (hs : s ∈ allSamples 2 6) :
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program throughSix)).eval s.word [] s.time=some s.label := by
  have h := List.all_eq_true.mp throughSix_check s hs
  have ht := (allSamples_valid 2 6 s hs).2.1
  rw [ht]
  exact beq_iff_eq.mp h

theorem not_trial_six : ¬ CNF.CNFTrial 2 6 := by
  intro trial
  have unsat := (GroupedSamples.trial_iff_unsat (r:=2) (horizon:=6) (by decide)).mp trial
  exact unsat ((GroupedSamples.compile_correct (q:=2) (by decide) _).mpr
    ⟨SynthesisTable.program throughSix,throughSix_fits⟩)

theorem not_trial_at_most_six {horizon : Nat} (le : horizon≤6) : ¬ CNF.CNFTrial 2 horizon :=
  fun h => not_trial_six (CNF.cnfTrial_up h le)

/-- A third control extends the exact finite witness to length seven. -/
def throughSeven := table [0,40,49,19,35,18,53,43,15,1,38,14,28,16,21,28,0,20]

#guard (CNF.fastSamples 2 7).length == 248
#guard (CNF.fastSamples 2 7).all (passes throughSeven)

theorem throughSeven_check : (allSamples 2 7).all (passes throughSeven) = true := by
  rw [← CNF.fastSamples_eq]
  decide

theorem throughSeven_fits (s : Sample) (hs : s ∈ allSamples 2 7) :
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program throughSeven)).eval s.word [] s.time=some s.label := by
  have h := List.all_eq_true.mp throughSeven_check s hs
  have ht := (allSamples_valid 2 7 s hs).2.1
  rw [ht]
  exact beq_iff_eq.mp h

theorem not_trial_seven : ¬ CNF.CNFTrial 2 7 := by
  intro trial
  have unsat := (GroupedSamples.trial_iff_unsat (r:=2) (horizon:=7) (by decide)).mp trial
  exact unsat ((GroupedSamples.compile_correct (q:=2) (by decide) _).mpr
    ⟨SynthesisTable.program throughSeven,throughSeven_fits⟩)

theorem not_trial_at_most_seven {horizon : Nat} (le : horizon≤7) : ¬ CNF.CNFTrial 2 horizon :=
  fun h => not_trial_seven (CNF.cnfTrial_up h le)

/-- A fourth control extends the exact finite witness to length eight. -/
def throughEight := table [8,0,13,19,35,18,53,22,43,1,29,15,28,16,21,28,0,47]

#guard (CNF.fastSamples 2 8).length == 504
#guard (CNF.fastSamples 2 8).all (passes throughEight)

theorem throughEight_check : (allSamples 2 8).all (passes throughEight) = true := by
  rw [← CNF.fastSamples_eq]
  decide

theorem throughEight_fits (s : Sample) (hs : s ∈ allSamples 2 8) :
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program throughEight)).eval s.word [] s.time=some s.label := by
  have h := List.all_eq_true.mp throughEight_check s hs
  have ht := (allSamples_valid 2 8 s hs).2.1
  rw [ht]
  exact beq_iff_eq.mp h

theorem not_trial_eight : ¬ CNF.CNFTrial 2 8 := by
  intro trial
  have unsat := (GroupedSamples.trial_iff_unsat (r:=2) (horizon:=8) (by decide)).mp trial
  exact unsat ((GroupedSamples.compile_correct (q:=2) (by decide) _).mpr
    ⟨SynthesisTable.program throughEight,throughEight_fits⟩)

theorem not_trial_at_most_eight {horizon : Nat} (le : horizon≤8) : ¬ CNF.CNFTrial 2 horizon :=
  fun h => not_trial_eight (CNF.cnfTrial_up h le)

end PvsNP.TwoStateWitnesses
