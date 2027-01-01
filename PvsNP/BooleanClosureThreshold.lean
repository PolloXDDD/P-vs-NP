import PvsNP.BooleanClosureWalk

/-! Degree caps are monotone for the numbered checker, including
the clause-scope admission guard. Hence the simple-cycle family has
an exact minimum refutation degree of three for every k >= 2. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure

theorem raw_mono {n d e : Nat} {f : Formula} {rows : List Poly} {s : Step} {p : Poly}
    (le : d≤e) (h : raw n d f rows s=some p) : raw n e f rows s=some p := by
  cases s with
  | input i =>
    unfold raw at h ⊢
    cases c : f[i]? with
    | none => simp [c] at h
    | some c' =>
      simp only [c] at h ⊢
      change (if (InterfaceTable.clauseScope c').length≤d then some (clauseFalse n c') else none)=some p at h
      change (if (InterfaceTable.clauseScope c').length≤e then some (clauseFalse n c') else none)=some p
      split at h
      next guard => simp [Nat.le_trans guard le,h]
      next => contradiction
  | add i j => exact h
  | multiply i l => exact h

theorem next_mono {n d e : Nat} {f : Formula} {rows : List Poly} {s : Step} {p : Poly}
    (le : d≤e) (h : next n d f rows s=some p) : next n e f rows s=some p := by
  unfold next at h ⊢
  cases r : raw n d f rows s with
  | none => simp [r] at h
  | some q =>
    rw [r] at h
    change (if degreeOK n d (reduce q) then some (reduce q) else none)=some p at h
    split at h
    next yes =>
      rw [raw_mono le r]
      change (if degreeOK n e (reduce q) then some (reduce q) else none)=some p
      simp [cap_mono yes le,h]
    next => contradiction

theorem replay_mono {n d e : Nat} {f : Formula} {rows out : List Poly} {ss : List Step}
    (le : d≤e) (h : replay n d f ss rows=some out) : replay n e f ss rows=some out := by
  induction ss generalizing rows with
  | nil => exact h
  | cons s ss ih =>
    unfold replay at h ⊢
    cases r : next n d f rows s with
    | none => simp [r] at h
    | some p =>
      rw [r] at h
      rw [next_mono le r]
      exact ih h

theorem verify_mono {n d e : Nat} {f : Formula} {ss : List Step}
    (le : d≤e) (h : Calculus.verify n d f ss=true) : Calculus.verify n e f ss=true := by
  obtain ⟨bd,ok⟩ := Bool.and_eq_true_iff.mp h
  cases r : replay n d f ss [] with
  | none => simp [r] at ok
  | some out =>
    rw [r] at ok
    unfold Calculus.verify
    rw [bd,replay_mono le r]
    exact ok

theorem chain_refutation_iff_degree {k d : Nat} (hk : 2≤k) :
    (∃ ss,Calculus.verify (2*k+1) d (chain k) ss=true) ↔ 3≤d := by
  constructor
  · rintro ⟨ss,ok⟩
    by_cases h : 3≤d
    · exact h
    · have le : d≤2 := by omega
      exact False.elim (chain_no_degree_two hk ⟨ss,verify_mono le ok⟩)
  · intro le
    obtain ⟨ss,ok⟩ := chain_degree_three hk
    exact ⟨ss,verify_mono le ok⟩

theorem chain_detector_iff_degree {k d : Nat} (hk : 2≤k) :
    detect (2*k+1) d (chain k)=true ↔ 3≤d := by
  rw [←exported_iff_detect,exported_iff_numbered]
  exact chain_refutation_iff_degree hk

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
