import PvsNP.Printing.Trace
import PvsNP.CNFTrial

/-!
Cook–Levin in the project's concrete model. The transformation is the
existing verifierCode, including dense renaming. The source budget is
transported to the original machine by the finite-stack simulation.
-/
set_option autoImplicit false
namespace PvsNP
open Printer Simulation.Stacks CNF

namespace Printing

/-- All five blocks of the bounded-computation CNF admit the same
    ordered traversal. The certificate length is capped before printing. -/
theorem compile_cost {X : Type} {Γ : Context X} {x : X → Bits} {b T : X → Nat}
    (m : Machine) (hx : Build Γ x) (hb : Number Γ b) (ht : Number Γ T) :
    Emits Γ (fun y => ComputeCNF.compile m (x y) (b y) (T y)) := by
  have zero := Number.const (Γ:=Γ) 0
  have cert := scale 3 (window_size ht)
  have length := scale 2 cert
  have cap := hb.min ht.succ
  have start := (length.add cap).succ
  exact ((((tape_cost ht zero).append (fixed_cost ht zero hx)).append
    (tape_cost ht cert)).append (bounded_cost ht cert length cap)).append
    (trace m ht ht start zero cert)

end Printing

namespace ComputeCNF

/-- The clock for the printer is independent of the input, and the
    printer does not require the verifier to be total. -/
theorem verifierCode_printable (m : Machine) (p b : Bound) :
    Printable (verifierCode m p b) :=
  (Printing.compile_cost m Build.raw (Build.raw.length.bound b)
    (verifier_horizon p b)).dense_code.printable

theorem verifierCode_polytime (m : Machine) (p b : Bound) :
    PolyMap (verifierCode m p b) :=
  (verifierCode_printable m p b).polyMap

theorem reduction {m : Machine} {p b : Bound} {L : Language} (v : Verifies m p b L) :
    Reduces L LanguageOfCNF :=
  ⟨verifierCode m p b,verifierCode_polytime m p b,verifierCode_correct v⟩

/-- A time statement in the original model. Given any decider for the
    target, the linked single-work-tape machine decides the source. -/
theorem lift_decider {m t : Machine} {p b d : Bound} {L : Language}
    (v : Verifies m p b L) (h : Decides t d LanguageOfCNF) :
    ∃ u c, Decides u c L :=
  (reduction v).in_p ⟨t,d,h⟩

end ComputeCNF

/-- Every NP language reduces in polynomial time to the bit language of
    the eleven-state verifier, which itself belongs to NP. -/
theorem cook_levin : NPComplete LanguageOfCNF := by
  refine ⟨language_in_np, fun L h => ?_⟩
  obtain ⟨_,_,_,v⟩ := h
  exact ComputeCNF.reduction v

theorem p_eq_np_iff_cnf : PEqualsNP ↔ InP LanguageOfCNF :=
  cook_levin.criterion

/-- A single decidable family with no verifier quantifier characterizes
    separation. The unbounded outer quantifiers are still unresolved. -/
theorem separation_iff_cnf_trials : ¬ PEqualsNP ↔ ∀ r, ∃ t, CNFTrial r t :=
  (not_congr p_eq_np_iff_cnf).trans cnf_trials_iff_outside.symm

theorem equality_iff_empty_cnf_row : PEqualsNP ↔ ∃ r, ∀ t, ¬ CNFTrial r t :=
  p_eq_np_iff_cnf.trans cnf_in_p_iff_empty_row

end PvsNP
