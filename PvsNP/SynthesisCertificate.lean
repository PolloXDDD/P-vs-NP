import PvsNP.CompactSamples
import PvsNP.LinearSamples
import PvsNP.SynthesisSamples
import PvsNP.FastSamples
import PvsNP.GroupedSamples
import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-!
The exact clause list is exported to the standard DIMACS printer and
checked against an external LRAT certificate by Lean's proved checker.
The external solver is not a proof oracle.
-/
set_option autoImplicit false
namespace PvsNP.SynthesisCertificate
open CNF
open CircuitCNF (Model Assignment)
open Std.Tactic.BVDecide.LRAT

def toStd (f : Formula) : Std.Sat.CNF Nat :=
  ⟨(f.map (fun c => c.map (fun l => (l.index,l.positive)))).toArray⟩

theorem model_iff_eval (a : Assignment) (f : Formula) :
    Model a f ↔ (toStd f).eval a = true := by
  simp [Model,toStd,Std.Sat.CNF.eval,Std.Sat.CNF.Clause.eval,
    List.any_eq_true,List.all_eq_true]

theorem unsat_of_std {f : Formula} (h : (toStd f).Unsat) : ¬ Satisfiable f := by
  rintro ⟨a,ha⟩
  have ht := (model_iff_eval a f).mp ha
  rw [h a] at ht
  contradiction

def dimacs (f : Formula) : String := (toStd f).dimacs

def verify (f : Formula) (proof : Array IntAction) : Bool :=
  check proof (toStd f)

theorem verify_sound {f : Formula} {proof : Array IntAction}
    (h : verify f proof=true) : ¬ Satisfiable f :=
  unsat_of_std (check_sound proof (toStd f) h)

/-- This conclusion concerns a finite resource level only. The certificate
    must check against the actual symbolic formula, not a solver's report. -/
theorem verified_trial {r horizon : Nat} (hr : 0<r) (ss : List SynthesisSamples.Sample)
    (valid : ∀ s ∈ ss, (r<s.word.length ∧ s.word.length≤horizon) ∧
      s.time=(budget r).atSize s.word.length ∧ (LanguageOfCNF s.word ↔ s.label=true))
    (proof : Array IntAction)
    (checked : verify (SynthesisSamples.compile hr ss) proof=true) : CNFTrial r horizon :=
  SynthesisSamples.unsat_implies_trial hr ss valid (verify_sound checked)

theorem verified_fast_trial {r horizon : Nat} (hr : 0<r) (ss : List SynthesisSamples.Sample)
    (valid : ∀ s ∈ ss, (r<s.word.length ∧ s.word.length≤horizon) ∧
      s.time=(budget r).atSize s.word.length ∧ (LanguageOfCNF s.word ↔ s.label=true))
    (proof : Array IntAction)
    (checked : verify (FastSamples.compile hr ss) proof=true) : CNFTrial r horizon :=
  FastSamples.unsat_implies_trial hr ss valid (verify_sound checked)

theorem verified_grouped_trial {r horizon : Nat} (hr : 0<r) (ss : List SynthesisSamples.Sample)
    (valid : ∀ s ∈ ss, (r<s.word.length ∧ s.word.length≤horizon) ∧
      s.time=(budget r).atSize s.word.length ∧ (LanguageOfCNF s.word ↔ s.label=true))
    (proof : Array IntAction)
    (checked : verify (GroupedSamples.compile hr ss) proof=true) : CNFTrial r horizon :=
  GroupedSamples.unsat_implies_trial hr ss valid (verify_sound checked)

theorem verified_linear_trial {r horizon : Nat} (hr : 0<r) (ss : List SynthesisSamples.Sample)
    (valid : ∀ s ∈ ss, (r<s.word.length ∧ s.word.length≤horizon) ∧
      s.time=(budget r).atSize s.word.length ∧ (LanguageOfCNF s.word ↔ s.label=true))
    (proof : Array IntAction)
    (checked : verify (LinearSamples.compile hr ss) proof=true) : CNFTrial r horizon :=
  LinearSamples.unsat_implies_trial hr ss valid (verify_sound checked)

theorem verified_compact_trial {r horizon : Nat} (hr : 0<r) (ss : List SynthesisSamples.Sample)
    (valid : ∀ s ∈ ss, (r<s.word.length ∧ s.word.length≤horizon) ∧
      s.time=(budget r).atSize s.word.length ∧ (LanguageOfCNF s.word ↔ s.label=true))
    (proof : Array IntAction)
    (checked : verify (CompactSamples.compile hr ss) proof=true) : CNFTrial r horizon :=
  CompactSamples.unsat_implies_trial hr ss valid (verify_sound checked)

end PvsNP.SynthesisCertificate
