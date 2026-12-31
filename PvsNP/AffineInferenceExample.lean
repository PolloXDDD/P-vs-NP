import PvsNP.AffineInferenceBounds

/-! Four nonparallel lines partition the three-dimensional Boolean
cube. No pair is mergeable, so the local affine fixed point alone
does not decide every instance. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union

def fourLines : FormCNF :=
  [[(([false,true,false],false),true), (([false,false,true],false),true)],
   [(([true,false,false],false),true), (([false,true,true],false),false)],
   [(([false,true,false],false),false), (([true,false,true],false),false)],
   [(([true,false,false],false),false), (([false,false,true],false),false)]]

theorem four_lines_fixed :
    ((prepare 3 [] fourLines).map fun p => (p.1.key.free,p.2.length,early p)) =
      some (3,4,false) := by decide

theorem four_lines_bounded : FormBounded 3 fourLines := by
  intro c hc l hl
  simp [fourLines] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp at hl <;>
    rcases hl with rfl | rfl <;> decide

theorem four_lines_zero : countForms 3 [] fourLines=0 := by
  rw [count_forms_exact (by simp [Bounded]) four_lines_bounded]
  decide

theorem four_lines_unsat : inferredCount 3 [] fourLines=0 := by
  rw [inferred_count_exact (by simp [Bounded]) four_lines_bounded,four_lines_zero]
  rfl

theorem four_lines_no_early :
    inferredDecision 3 [] fourLines=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have h := (inferred_decision_exact (by simp [Bounded]) four_lines_bounded).mp yes
  rw [four_lines_zero] at h
  omega

end PvsNP.CNF.Affine.Union
