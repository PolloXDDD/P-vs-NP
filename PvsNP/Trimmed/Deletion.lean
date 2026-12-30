import PvsNP.Trimmed.Family

/-!
Delete an arbitrary set of events after observing the run. A cap D
on each charge limits the loss from h deletions to D*h, even when
the original costs are unbounded. This also gives a frequency bound.
-/
set_option autoImplicit false
namespace PvsNP.Trimmed
open TimeSpace Cumulative CNF

def kept (E : Nat → Bool) (xs : List Nat) := xs.filter fun i => !(E i)

theorem capped_sublist (D : Nat) (w : Nat → Nat) {xs ys : List Nat} (h : xs.Sublist ys) :
    capped D w xs ≤ capped D w ys := by
  unfold capped
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
    rw [List.map_cons,List.sum_cons]
    omega
  | cons_cons _ _ ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add_left ih _

theorem capped_upper {D B : Nat} {w : Nat → Nat} {xs : List Nat}
    (le : ∀ i ∈ xs, w i ≤ B) : capped D w xs ≤ B * xs.length := by
  induction xs with
  | nil => simp [capped]
  | cons x xs ih =>
    have h := le x (List.mem_cons_self ..)
    have tail := ih (fun i hi => le i (List.mem_cons_of_mem _ hi))
    unfold capped at *
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem deletion_loss (D : Nat) (w : Nat → Nat) (E : Nat → Bool) (xs : List Nat) :
    capped D w xs ≤ D * (xs.filter E).length + capped D w (kept E xs) := by
  unfold capped kept
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : E x <;> simp [h,Nat.mul_succ] <;> omega

theorem after_deletion {g D : Nat} {w : Nat → Nat} {xs : List Nat}
    (bound : D*g ≤ capped D w xs) (E : Nat → Bool) :
    D * (g - (xs.filter E).length) ≤ capped D w (kept E xs) := by
  have := deletion_loss D w E xs
  rw [Nat.mul_sub]
  omega

theorem depth_square {n k : Nat} (scale : Scale n k) :
    n*n ≤ 512 * (depth k * middle k n) * n.log2 := by
  have h := scale.square
  rw [←margin_eq scale.large,show 4*margin k = 2*depth k by unfold depth; omega,
    Nat.mul_assoc 2,←Nat.mul_assoc 256 2] at h
  exact h

/-- After discarding up to a quarter of the input length in events,
    at least half of the lower bound remains. -/
theorem trimmed {n k : Nat} (scale : Scale n k) {w : Nat → Nat} {xs : List Nat}
    (bound : depth k * middle k n ≤ capped (depth k) w xs) (E : Nat → Bool)
    (few : (xs.filter E).length ≤ n/4) :
    n*n ≤ 1024 * capped (depth k) w (kept E xs) * n.log2 := by
  have ratio := scale.bounds.2.2.1
  have small : 2 * (xs.filter E).length ≤ middle k n := by omega
  have loss := Nat.mul_le_mul_left (depth k) small
  rw [Nat.mul_left_comm] at loss
  have := deletion_loss (depth k) w E xs
  apply Nat.le_trans (depth_square scale)
  exact Nat.mul_le_mul_right _ (by omega)

/-- An upper bound B on all nonexceptional weights gives a lower
    bound on the number of exceptional crossings. -/
theorem frequent {n k : Nat} (scale : Scale n k) {w : Nat → Nat} {xs : List Nat}
    (bound : depth k * middle k n ≤ capped (depth k) w xs) {E : Nat → Bool} {B : Nat}
    (small : ∀ i ∈ xs, E i = false → w i ≤ B)
    (short : 1024 * (B * xs.length) * n.log2 < n*n) :
    n/4 < (xs.filter E).length := by
  apply Nat.lt_of_not_ge
  intro few
  have low := trimmed scale bound E few
  have upper : capped (depth k) w (kept E xs) ≤ B * xs.length := by
    have sub : (kept E xs).Sublist xs := List.filter_sublist
    apply Nat.le_trans _ (Nat.mul_le_mul_left B sub.length_le)
    apply capped_upper
    intro i hi
    obtain ⟨hm,he⟩ := List.mem_filter.mp hi
    exact small i hm (by simpa using he)
  exact Nat.not_le_of_lt short (Nat.le_trans low
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)))

def radiusWeight (q : Nat) (r : Nat → Nat) (i : Nat) := q.log2 + 5*r i + 5

theorem dense_cost {m : Machine} {x : Bits} {t : Nat} {r : Nat → Nat}
    (sp : During m x t r) (R : Nat) :
    Covers dense m x R t {state := m.start} (radiusWeight m.q r) := by
  intro i hi c hc
  have h := radius_le R (sp i hi c hc)
  change (packet (mark R c)).length ≤ m.q.log2 + 5*r i + 5
  rw [packet_length]
  omega

namespace Sample
variable {ss : List Scheme} {n : Nat} (a : Sample ss n)

theorem visits_sublist (m : Machine) (t : Nat) :
    (a.visits m t).Sublist (List.range' 1 t) := events_sublist ..

theorem visits_nodup (m : Machine) (t : Nat) :
    (a.visits m t).Nodup := (List.nodup_range' 1).sublist (a.visits_sublist m t)

theorem visits_length (m : Machine) (t : Nat) :
    (a.visits m t).length ≤ t := by simpa using (a.visits_sublist m t).length_le

theorem radius_bound (hs : dense ∈ ss) {m : Machine} (ok : Eligible m n)
    (yes : AcceptsYes m n) {t : Nat} (reject : m.eval a.input [] t = some false)
    {r : Nat → Nat} (sp : During m a.input t r) :
    depth a.k * middle a.k n ≤ capped (depth a.k) (radiusWeight m.q r) (a.visits m t) :=
  a.local_cost hs ok yes reject (dense_cost sp _)

/-- Only deleted crossings of the middle count against the allowance. -/
theorem trimmed_radius (hs : dense ∈ ss) {m : Machine} (ok : Eligible m n)
    (yes : AcceptsYes m n) {t : Nat} (reject : m.eval a.input [] t = some false)
    {r : Nat → Nat} (sp : During m a.input t r)
    (E : Nat → Bool) (few : ((a.visits m t).filter E).length ≤ n/4) :
    n*n ≤ 1024 * capped (depth a.k) (radiusWeight m.q r) (kept E (a.visits m t)) * n.log2 :=
  trimmed a.scale (a.radius_bound hs ok yes reject sp) E few

/-- The full-budget inequality of TRIMMED.md follows by inclusion. -/
theorem trimmed_budget (hs : dense ∈ ss) {m : Machine} (ok : Eligible m n)
    (yes : AcceptsYes m n) {t : Nat} (reject : m.eval a.input [] t = some false)
    {r : Nat → Nat} (sp : During m a.input t r)
    (E : Nat → Bool) (few : ((List.range' 1 t).filter E).length ≤ n/4) :
    n*n ≤ 1024 * capped (depth a.k) (radiusWeight m.q r) (kept E (List.range' 1 t)) * n.log2 := by
  have sub := a.visits_sublist m t
  exact Nat.le_trans (a.trimmed_radius hs ok yes reject sp E
    (Nat.le_trans (sub.filter E).length_le few))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (capped_sublist _ _ (sub.filter _))))

theorem frequent_radius (hs : dense ∈ ss) {m : Machine} (ok : Eligible m n)
    (yes : AcceptsYes m n) {t : Nat} (reject : m.eval a.input [] t = some false)
    {r : Nat → Nat} (sp : During m a.input t r) (R : Nat)
    (short : 1024 * ((m.q.log2 + 5*R + 5) * (a.visits m t).length) * n.log2 < n*n) :
    n/4 < ((a.visits m t).filter fun i => decide (R < r i)).length := by
  refine frequent a.scale (a.radius_bound hs ok yes reject sp) ?_ short
  intro i _ h
  simp at h
  unfold radiusWeight
  omega

end Sample

noncomputable def witness {n : Nat} (large : threshold ≤ n) : Sample [dense] n :=
  Classical.choice (sample_exists large (fun _ h => menu_room h (by decide)))

/-- One common sequence, independent of the fixed deterministic decider. -/
theorem eventually_trimmed (m : Machine) (p : Bound) (dec : Decides m p LanguageOfCNF)
    {n : Nat} (late : outset m.q ≤ n) :
    let a := witness (Nat.le_trans (threshold_le _) late)
    a.input.length = n ∧ ¬ Satisfiable a.formula ∧
    ∀ t r, (∃ b, m.eval a.input [] t = some b) → During m a.input t r →
      ∀ E, ((a.visits m t).filter E).length ≤ n/4 →
        n*n ≤ 1024 * capped (depth a.k) (radiusWeight m.q r) (kept E (a.visits m t)) * n.log2 := by
  let a := witness (Nat.le_trans (threshold_le _) late)
  refine ⟨a.length,a.no,?_⟩
  rintro t r ⟨b,run⟩ sp
  exact a.trimmed_radius (List.mem_cons_self ..) (.inr late) (decider_yes dec n)
    (a.rejection dec run) sp

end PvsNP.Trimmed
