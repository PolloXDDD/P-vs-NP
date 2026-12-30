import PvsNP.TimeSpace.Simultaneous

/-!
A single sequence of canonical no-instances, chosen before considering
the decider. For every fixed finite control the bound holds on every
sufficiently long member, and for every actual rejecting budget there.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF

theorem Scale.control_range {n k q : Nat} (scale : Scale n k)
    (fits : 24576*q*n.log2^2 ≤ n) : q ≤ stateCap k := by
  have h := scale.bounds
  have est : n ≤ 192*2^k*n.log2^2 := by
    apply Nat.le_trans h.2.1
    rw [volume_eq,Nat.mul_comm (k*k),←Nat.mul_assoc,Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h.1 h.1)
  have le := Nat.le_trans fits est
  rw [show 24576 = 192*128 by decide, Nat.mul_assoc 192 128 q] at le
  have pos := Nat.mul_pos scale.log_pos scale.log_pos
  rw [← Nat.pow_two] at pos
  have smaller := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right le pos) (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
  rwa [Nat.mul_comm]

def outset (q : Nat) : Nat := 4 * chunk (max 10 (q.log2 + 8))

theorem chunk_mono {i j : Nat} (h : i ≤ j) : chunk i ≤ chunk j :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) h)) h)

theorem threshold_le (q : Nat) : threshold ≤ outset q :=
  Nat.mul_le_mul_left _ (chunk_mono (Nat.le_max_left ..))

theorem Scale.fixed_control {n k q : Nat} (scale : Scale n k) (late : outset q ≤ n) :
    q ≤ stateCap k := by
  have hk : q.log2 + 8 ≤ k := by
    apply Nat.le_of_not_gt
    intro lt
    have step := chunk_mono (Nat.le_trans (show k+1 ≤ q.log2+8 from lt)
      (Nat.le_max_right 10 _))
    exact Nat.not_le_of_lt scale.hi (Nat.le_trans (Nat.mul_le_mul_left 4 step) late)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
  have h := Nat.mul_le_mul_right 128 (Nat.le_of_lt (Nat.lt_log2_self (n := q)))
  rw [show 128 = 2^7 by decide,←Nat.pow_add] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

/-- No complexity claim about finding the selected word is made. -/
noncomputable def hardFormula (n : Nat) : Formula :=
  if h : threshold ≤ n then
    Classical.choose (Classical.choose_spec (simultaneous n h)).2
  else []

theorem sequence_spec {n : Nat} (large : threshold ≤ n) :
    (formulaCode (hardFormula n)).length = n ∧ ¬ Satisfiable (hardFormula n) ∧
    ∀ m : Machine, (24576*m.q*n.log2^2 ≤ n ∨ outset m.q ≤ n) → AcceptsYes m n →
      ∀ T s, m.eval (formulaCode (hardFormula n)) [] T = some false →
        Span m (formulaCode (hardFormula n)) T s →
        n*n ≤ 512 * (T * (m.q.log2 + 4*s + 4)) * n.log2 := by
  rw [hardFormula,dite_eq_left large]
  have scale := (Classical.choose_spec (simultaneous n large)).1
  obtain ⟨len,no,h⟩ := Classical.choose_spec (Classical.choose_spec (simultaneous n large)).2
  exact ⟨len,no,fun m cap => h m (cap.elim scale.control_range scale.fixed_control)⟩

/-- The sequence is common to all deciders, including any hypothetical
    polynomial decider. Its actual rejecting runs are charged here. -/
theorem eventually_hard (m : Machine) (p : Bound) (dec : Decides m p LanguageOfCNF)
    {n : Nat} (late : outset m.q ≤ n) :
    (formulaCode (hardFormula n)).length = n ∧ ¬ Satisfiable (hardFormula n) ∧
    ∀ T s, (∃ b, m.eval (formulaCode (hardFormula n)) [] T = some b) →
      Span m (formulaCode (hardFormula n)) T s →
      n*n ≤ 512 * (T * (m.q.log2 + 4*s + 4)) * n.log2 := by
  obtain ⟨len,no,h⟩ := sequence_spec (Nat.le_trans (threshold_le _) late)
  refine ⟨len,no,?_⟩
  rintro T s ⟨b,run⟩ sp
  apply h m (.inr late) (decider_yes dec n) T s _ sp
  obtain ⟨v,ref,ok⟩ := dec (formulaCode (hardFormula n))
  have e := unique_answer run ref
  have ne : b ≠ true := fun ht => no ((language_iff_sat _).mp (ok.mpr (e.symm.trans ht)))
  cases b with
  | false => exact run
  | true => contradiction

end PvsNP.TimeSpace
