import PvsNP.TwoStateWitnesses

/-! The length-eight witness does not decide the entire CNF language. -/
namespace PvsNP.TwoStateWitnesses
open SynthesisSamples

def eightCounterexample : Bits := [true,false,false,false,true,false,true,false,false]

theorem eightCounterexample_result : result throughEight eightCounterexample = some true := by
  decide

theorem eightCounterexample_label : (labelled 2 eightCounterexample).label = false := by
  rw [← CNF.fastLabel_eq]
  decide

theorem throughEight_refuted : ¬ CorrectAt
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program throughEight))
    (budget 2) CNF.LanguageOfCNF eightCounterexample :=
  false_positive_refutes _ _ eightCounterexample_result eightCounterexample_label

end PvsNP.TwoStateWitnesses
