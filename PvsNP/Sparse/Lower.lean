import PvsNP.Sparse.Packet
import PvsNP.Trimmed.Spread

/-!
Sparse-space lower bounds on the very same inputs as the radius
and peak-space tradeoffs. A single distant work symbol now pays
only for its distance in bits. The spatial form counts distinct
input boundaries, irrespective of repeated visits.
-/
set_option autoImplicit false
namespace PvsNP.Sparse
open TimeSpace Cumulative Trimmed CNF

/-- The number of occupied cells immediately after i steps.
    The window of radius 2i contains every possible write so far. -/
def ink (m : Machine) (x : Bits) (i : Nat) : Nat :=
  match atTime m x i with
  | .halt _ => 0
  | .live c => (support c (2*i)).length

theorem ink_exact {m : Machine} {x : Bits} {i : Nat} {c : Config m.q}
    (live : atTime m x i = .live c) (s : Nat) : ink m x i ≤ s ↔ Few s c := by
  rw [ink,live]
  constructor
  · intro le zs nd written
    exact Nat.le_trans (support_exact (captured m x i i (Nat.le_refl i) c live) zs nd written) le
  · exact fun small => support_bound small _

theorem ink_occupancy (m : Machine) (x : Bits) (t : Nat) :
    Occupancy m x t (ink m x) := by
  intro i _ c live
  exact (ink_exact live _).mp (Nat.le_refl _)

theorem ink_gt {m : Machine} {x : Bits} {i s : Nat} :
    s < ink m x i ↔ ∃ c, atTime m x i = .live c ∧
      ∃ zs : List Int, zs.Nodup ∧ s < zs.length ∧ ∀ z ∈ zs, c.work z ≠ none := by
  constructor
  · intro gt
    cases e : atTime m x i with
    | halt => simp [ink,e] at gt
    | live c =>
      refine ⟨c,rfl,support c (2*i),(cells_nodup ..).filter _,by simpa [ink,e] using gt,?_⟩
      intro z hz
      have h := (List.mem_filter.mp hz).2
      intro eq
      simp [eq] at h
  · rintro ⟨c,live,zs,nd,len,nonblank⟩
    exact Nat.lt_of_not_ge fun le => Nat.not_le_of_lt len ((ink_exact live _).mp le zs nd nonblank)

noncomputable def sample {n : Nat} (large : threshold ≤ n) : Sample [dense,sparse] n :=
  Classical.choice (sample_exists large (fun _ h => menu_room h (by decide)))

variable {ss : List Scheme} {n : Nat} (a : Sample ss n)

/-- The parameters h may be chosen independently at each step.
    The deletion set may be chosen after the parameters. -/
theorem trimmed_occupancy (hs : sparse ∈ ss) {m : Machine} (ok : Eligible m n)
    (yes : AcceptsYes m n) {t : Nat} (reject : m.eval a.input [] t = some false)
    {r s : Nat → Nat} (rad : During m a.input t r) (occ : Occupancy m a.input t s)
    (h : Nat → Nat) (E : Nat → Bool) (few : ((a.visits m t).filter E).length ≤ n/4) :
    n*n ≤ 1024 * capped (depth a.k) (weights m.q h r s) (kept E (a.visits m t)) * n.log2 :=
  trimmed a.scale (a.local_cost hs ok yes reject (sparse_cost rad occ h _)) E few

/-- A uniform bound on simultaneous nonblank cells suffices.
    The machine can visit arbitrarily many distinct cells over time. -/
theorem peak_occupancy (hs : sparse ∈ ss) {m : Machine} (ok : Eligible m n)
    (yes : AcceptsYes m n) {t : Nat} (reject : m.eval a.input [] t = some false)
    {s : Nat} (occ : Occupancy m a.input t (fun _ => s)) (h : Nat) :
    n*n ≤ 512 * (price m.q h (2*t) s * (a.visits m t).length) * n.log2 := by
  have rad : During m a.input t (fun _ => 2*t) := captured m a.input t
  have low := a.local_cost hs ok yes reject (sparse_cost rad occ (fun _ => h) _)
  exact Nat.le_trans (depth_square a.scale) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.le_trans low (capped_upper (by intro; intro; exact Nat.le_refl _)))))

/-- Middle boundaries at which some arrival has more than s
    simultaneously nonblank work cells. -/
def busy (m : Machine) (t s : Nat) :=
  a.sites m t (fun i => decide (s < ink m a.input i))

theorem busy_spec {m : Machine} {t s p : Nat} :
    p ∈ busy a m t s ↔ p ∈ boundaries a.k n ∧
    ∃ i ∈ times m a.input [p] t, ∃ c, atTime m a.input i = .live c ∧
      ∃ zs : List Int, zs.Nodup ∧ s < zs.length ∧ ∀ z ∈ zs, c.work z ≠ none := by
  simp only [busy,Sample.mem_sites,decide_eq_true_eq,ink_gt]

theorem busy_nodup (m : Machine) (t s : Nat) : (busy a m t s).Nodup :=
  a.sites_nodup ..

theorem busy_majority (hs : sparse ∈ ss) {m : Machine} (ok : Eligible m n)
    (yes : AcceptsYes m n) {t : Nat} (reject : m.eval a.input [] t = some false)
    (h s : Nat)
    (short : 1024 * (price m.q h (2*t) s * (a.visits m t).length) * n.log2 < n*n) :
    middle a.k n < 2 * (busy a m t s).length ∧ n/4 < (busy a m t s).length := by
  have rad : During m a.input t (fun _ => 2*t) := captured m a.input t
  have cost := sparse_cost rad (ink_occupancy m a.input t) (fun _ => h) (2*clock m n a.k)
  refine a.spread hs ok yes reject cost (fun i => decide (s < ink m a.input i)) _ ?_ short
  intro i _ low
  simp at low
  exact price_mono (Nat.le_refl _) low

/-- All quantities in the numeric premise are explicit. No choice of
    storage schedule, and no bound on the visited span, is required. -/
theorem eventually_busy (m : Machine) (p : Bound) (dec : Decides m p LanguageOfCNF)
    {n : Nat} (late : outset m.q ≤ n) :
    let a := sample (Nat.le_trans (threshold_le _) late)
    a.input.length = n ∧ ¬ Satisfiable a.formula ∧
    ∀ t, (∃ b, m.eval a.input [] t = some b) → ∀ h s,
      1024 * (price m.q h (2*t) s * t) * n.log2 < n*n →
      middle a.k n < 2 * (busy a m t s).length ∧ n/4 < (busy a m t s).length := by
  let a := sample (Nat.le_trans (threshold_le _) late)
  refine ⟨a.length,a.no,?_⟩
  rintro t ⟨b,run⟩ h s short
  apply busy_majority a (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (.inr late) (decider_yes dec n) (a.rejection dec run) h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (a.visits_length m t)))) short

end PvsNP.Sparse
