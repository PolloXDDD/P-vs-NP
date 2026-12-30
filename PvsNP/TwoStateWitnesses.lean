import PvsNP.GroupedSamples

/-!
Three candidate tables obtained during counterexample-guided synthesis.
The claims use the full resource clock, not the shorter synthesis cap.
All three tables pass their samples but fail on an explicit additional input.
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

end PvsNP.TwoStateWitnesses
