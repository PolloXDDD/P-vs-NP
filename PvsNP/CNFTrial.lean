import PvsNP.CNFParse
import PvsNP.Stabilization

/-!
A concrete, decidable family of finite refutations with the verifier fixed
to the eleven-state CNF machine. No halting test or verifier search remains.
-/
set_option autoImplicit false
namespace PvsNP.CNF

theorem project_cnf : Criterion.Project verifier linear linear = LanguageOfCNF := by
  funext x
  apply propext
  rw [Criterion.project_spec]
  have same (w : Bits) : verifier.eval x w (linear.atSize (x.length+w.length)) =
      some (scan w (.boundary .fresh) 0 x) := by
    rw [linear_at]
    exact verifier.run_mono x w (by omega : x.length+1 ≤ x.length+w.length+1) _ _ (eval_scan x w)
  unfold LanguageOfCNF
  constructor
  · rintro ⟨w,len,yes⟩
    rw [same] at yes
    exact ⟨w,len,Option.some.inj yes⟩
  · rintro ⟨w,len,yes⟩
    exact ⟨w,len,by rw [same,yes]⟩

/-- For each candidate decider at resource level r, exhibit an input of
    length between r+1 and t where its answer is wrong or it times out.
    Words and certificates are enumerated by finite lists. -/
def CNFTrial (r t : Nat) : Prop :=
  ∀ m ∈ Control.pool r, ∃ x ∈ Prefix.words t, r < x.length ∧
    ¬ CorrectAt m (budget r) (Criterion.Project verifier linear linear) x

instance (r t : Nat) : Decidable (CNFTrial r t) := by
  unfold CNFTrial CorrectAt
  infer_instance

theorem cnfTrial_iff_works (r t : Nat) :
    CNFTrial r t ↔ Criterion.Works verifier linear linear r t :=
  ⟨fun h => ⟨(Criterion.halts_iff _ _).mp verifier_total _,h⟩,And.right⟩

theorem cnfTrial_up {r t T : Nat} (h : CNFTrial r t) (le : t ≤ T) : CNFTrial r T :=
  (cnfTrial_iff_works _ _).mpr (Criterion.works_up_of_total verifier_total
    ((cnfTrial_iff_works _ _).mp h) le)

theorem cnfTrial_down {r R t : Nat} (h : CNFTrial R t) (le : r ≤ R) : CNFTrial r t :=
  (cnfTrial_iff_works _ _).mpr (Criterion.works_down
    ((cnfTrial_iff_works _ _).mp h) le)

/-- This exact criterion addresses the concrete satisfiability language,
    not an unspecified NP verifier. -/
theorem cnf_trials_iff_outside :
    (∀ r, ∃ t, CNFTrial r t) ↔ ¬ InP LanguageOfCNF := by
  constructor
  · intro h
    have cofinal : ∀ n, ∃ r, n ≤ r ∧ ∃ t, Criterion.Works verifier linear linear r t := by
      intro n
      obtain ⟨t,works⟩ := h n
      exact ⟨n,Nat.le_refl _,t,(cnfTrial_iff_works _ _).mp works⟩
    have hard := (Criterion.cofinal_separates verifier linear linear cofinal).2
    rwa [project_cnf] at hard
  · intro h r
    have ok : Verifies verifier linear linear (Criterion.Project verifier linear linear) :=
      ⟨verifier_total,Criterion.project_spec _ _ _⟩
    have no : ¬ InP (Criterion.Project verifier linear linear) := by rwa [project_cnf]
    obtain ⟨t,works⟩ := Criterion.works_of_defeats ok
      ((outside_iff_defeats _).mp no r)
    exact ⟨t,(cnfTrial_iff_works _ _).mpr works⟩

theorem separation_of_cnf_trials (h : ∀ r, ∃ t, CNFTrial r t) :
    ¬ PEqualsNP := by
  intro eq
  exact cnf_trials_iff_outside.mp h ((eq _).mpr language_in_np)

/-- The dual form: a polynomial-time decider exists exactly when some
    resource level has no successful finite refutation at any horizon. -/
theorem cnf_in_p_iff_empty_row :
    InP LanguageOfCNF ↔ ∃ r, ∀ t, ¬ CNFTrial r t := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have all : ∀ r, ∃ t, CNFTrial r t := by
      intro r
      apply Classical.byContradiction
      intro none
      exact no ⟨r,fun t ht => none ⟨t,ht⟩⟩
    exact cnf_trials_iff_outside.mp all h
  · rintro ⟨r,h⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨t,yes⟩ := cnf_trials_iff_outside.mpr no r
    exact h t yes

end PvsNP.CNF
