import PvsNP.OrbitSearch
import PvsNP.DemandCriterion

/-! The orbit reduction preserves the finite criterion at every resource
level and horizon. The outer quantifiers are unchanged. -/
set_option autoImplicit false
namespace PvsNP.ControlSymmetry

theorem orbitSolve_false_iff {r t : Nat} (hr : 0<r) :
    orbitSolve hr (CNF.fastSamples r t)=false ↔ CNF.CNFTrial r t := by
  rw [orbitSolve_eq,PartialControl.solve_false_iff]

theorem orbitSolve_true_iff {r t : Nat} (hr : 0<r) :
    orbitSolve hr (CNF.fastSamples r t)=true ↔ ¬ CNF.CNFTrial r t := by
  rw [orbitSolve_eq,PartialControl.solve_true_iff]

theorem separation_iff_orbits :
    ¬ PEqualsNP ↔ ∀ r (hr : 0<r), ∃ t, orbitSolve hr (CNF.fastSamples r t)=false := by
  simp only [orbitSolve_eq,PartialControl.separation_iff_demand]

theorem equality_iff_orbits :
    PEqualsNP ↔ ∃ r, ∃ hr : 0<r, ∀ t, orbitSolve hr (CNF.fastSamples r t)=true := by
  simp only [orbitSolve_eq,PartialControl.equality_iff_demand]

end PvsNP.ControlSymmetry
