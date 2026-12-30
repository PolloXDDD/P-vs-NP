import PvsNP.PartialControl
import PvsNP.CookLevin
import PvsNP.FirstTrial.Exact

/-! Connect demand-driven finite synthesis to the exact Cook–Levin
criterion. These statements do not assert that either side holds. -/
set_option autoImplicit false
namespace PvsNP.PartialControl

theorem solve_true_iff {r horizon : Nat} (hr : 0<r) :
    solve hr (CNF.fastSamples r horizon)=true ↔ ¬ CNF.CNFTrial r horizon := by
  have h := solve_false_iff (horizon:=horizon) hr
  cases e : solve hr (CNF.fastSamples r horizon) <;> simp_all

/-- The only unbounded quantifiers left are the resource and horizon
    quantifiers. The inner Boolean search uses partial controls and
    requires neither SAT-solver axioms nor a halting oracle. -/
theorem separation_iff_demand :
    ¬ PEqualsNP ↔ ∀ r (hr : 0<r), ∃ t, solve hr (CNF.fastSamples r t)=false := by
  rw [separation_iff_cnf_trials]
  constructor
  · intro h r hr
    obtain ⟨t,ht⟩ := h r
    exact ⟨t,(solve_false_iff hr).mpr ht⟩
  · intro h r
    by_cases hr : 0<r
    · obtain ⟨t,ht⟩ := h r hr
      exact ⟨t,(solve_false_iff hr).mp ht⟩
    · have rz : r=0 := by omega
      subst r
      exact ⟨0,FirstTrial.zero_level 0⟩

theorem equality_iff_demand :
    PEqualsNP ↔ ∃ r, ∃ hr : 0<r, ∀ t, solve hr (CNF.fastSamples r t)=true := by
  rw [equality_iff_empty_cnf_row]
  constructor
  · rintro ⟨r,h⟩
    have hr : 0<r := by
      by_cases hp : 0<r
      · exact hp
      · have rz : r=0 := by omega
        subst r
        exact False.elim (h 0 (FirstTrial.zero_level 0))
    exact ⟨r,hr,fun t => (solve_true_iff hr).mpr (h t)⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,fun t => (solve_true_iff hr).mp (h t)⟩

end PvsNP.PartialControl
