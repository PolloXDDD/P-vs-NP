import PvsNP.PartialControl
import PvsNP.TwoStateWitnesses

/-! Kernel checks of a small demand-driven proof and a candidate from
the external full-clock search. No external search result is trusted. -/
set_option autoImplicit false
namespace PvsNP.PartialControl
open SynthesisSamples TwoStateWitnesses

theorem empty_samples :
    solve (by decide : 0<2) []=true := by decide

theorem zero_clock_failure :
    solve (by decide : 0<2) [⟨[true],true,0⟩]=false := by decide

/-- The same word with incompatible required answers cannot be fit by
any control. Its first transition is the only one queried at clock one. -/
theorem conflicting_halt :
    solve (by decide : 0<2) [⟨[true],true,1⟩,⟨[true],false,1⟩]=false := by decide

def demandCandidate := table [12,18,22,21,5,29,2,18,21,42,54,0,54,19,35,29,1,46]

def demandWords : List Bits :=
  [[false,false,false],[false,false,false,false],[false,false,false,false,false],
   [true,false,false],[true,false,false,false],[true,false,false,false,false],
   [true,false,false,false,true,false,false,false,false],
   [true,false,false,false,true,false,true,false,false],
   [true,false,false,false,true,true,false,false,false],
   [true,false,true,false,true,false,true,false,false],
   [true,false,true,true,false,true,true,false,false],
   [true,true,false,false,false]]

def demandSamples : List Sample := demandWords.map fun x =>
  ⟨x,CNF.fastLabel x,(budget 2).atSize x.length⟩

theorem demandCandidate_check : demandSamples.all (passes demandCandidate)=true := by decide

theorem demandCandidate_fits : Fits (by decide : 0<2) demandCandidate demandSamples := by
  intro s hs
  have ok := List.all_eq_true.mp demandCandidate_check s hs
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hs
  exact beq_iff_eq.mp ok

def demandCounterexample : Bits := [false,false,false,false,false,false,false,true,true]

theorem demandCounterexample_result : result demandCandidate demandCounterexample = some true := by decide

theorem demandCounterexample_label : (labelled 2 demandCounterexample).label=false := by
  rw [←CNF.fastLabel_eq]
  decide

theorem demandCandidate_refuted : ¬ CorrectAt
    (TrialNormal.machine (by decide : 0<2) (SynthesisTable.program demandCandidate))
    (budget 2) CNF.LanguageOfCNF demandCounterexample :=
  false_positive_refutes _ _ demandCounterexample_result demandCounterexample_label

end PvsNP.PartialControl
