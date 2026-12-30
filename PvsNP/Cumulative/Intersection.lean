import PvsNP.Cumulative.Boundary

/-!
Local separation at each boundary can be made simultaneous over
the boundaries, machines and rejection times. A bad word must be
one of the words admitting a short, injective description.
-/
set_option autoImplicit false
namespace PvsNP.Cumulative
open TimeSpace CNF

theorem short_count {A : Type} (xs : List A) (nd : xs.Nodup) (desc : A → Bits)
    (injective : ∀ u ∈ xs, ∀ v ∈ xs, desc u = desc v → u = v)
    (d : Nat) (short : ∀ u ∈ xs, (desc u).length < d) :
    xs.length ≤ 2^d := by
  cases d with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons => have := short _ (List.mem_cons_self ..); omega
  | succ d =>
    have sub : xs.map desc ⊆ Prefix.words d := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact (Prefix.mem_words ..).mpr (Nat.le_of_lt_succ (short u hu))
    have bound := List.Nodup.length_le_of_subset (Lookup.map_unique nd injective) sub
    rw [List.length_map] at bound
    rw [←Prefix.words_length]
    omega

/-- Use the third coordinate of the finite population for the input
    boundary here. It ranges over all p < n². -/
def Short (n k : Nat) (z : Budget) (x : Bits) : Prop :=
  z.store ∈ boundaries k n ∧ AcceptsYes z.machine n ∧
    z.machine.eval x [] z.time = some false ∧
    (wire z.machine x z.time z.store).length < 2*margin k

open Classical in
noncomputable def brief (n k : Nat) (z : Budget) :=
  (testSet k n).filter (fun x => decide (Short n k z x))

theorem brief_spec {n k : Nat} {z : Budget} {x : Bits} :
    x ∈ brief n k z ↔ x ∈ testSet k n ∧ Short n k z x := by
  simp [brief]

theorem brief_size {n k : Nat} (scale : Scale n k) (z : Budget) :
    (brief n k z).length ≤ 2^(2*margin k) := by
  apply short_count _ ((test_nodup scale).filter _) (fun x => wire z.machine x z.time z.store)
  · intro u hu v hv eq
    obtain ⟨au,hp,yes,ru,_⟩ := brief_spec.mp hu
    obtain ⟨av,_,_,rv,_⟩ := brief_spec.mp hv
    exact wire_inj scale hp z.machine yes au av ru rv eq
  · intro u hu
    exact (brief_spec.mp hu).2.2.2.2

noncomputable def rare (n k : Nat) :=
  (population n k).flatMap (brief n k)

theorem rare_bound {n k : Nat} (scale : Scale n k) :
    (rare n k).length ≤ 2^(3*margin k) := by
  have h := DecisionDiagram.flatMap_count _ (population n k) _ (fun z _ => brief_size scale z)
  apply Nat.le_trans h
  rw [show 3*margin k = 2*margin k + margin k by omega,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (population_bound scale)

theorem typical_exists {n k : Nat} (scale : Scale n k) :
    ∃ x ∈ testSet k n, x ∉ rare n k := by
  apply Classical.byContradiction
  intro bad
  have sub : testSet k n ⊆ rare n k :=
    fun x hx => Classical.byContradiction fun h => bad ⟨x,hx,h⟩
  have bound := Nat.le_trans (List.Nodup.length_le_of_subset (test_nodup scale) sub)
    (rare_bound scale)
  rw [test_size,←margin_eq scale.large] at bound
  have pos : 0 < margin k := Nat.mul_pos (by decide)
    (Nat.mul_pos (by have := scale.large; omega) (by have := cap_low scale.large; omega))
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)) bound

theorem typical_long {n k : Nat} (scale : Scale n k) {x : Bits} (hx : x ∈ testSet k n)
    (typical : x ∉ rare n k) (m : Machine) (cap : m.q ≤ stateCap k) (yes : AcceptsYes m n)
    {t : Nat} (soon : t < n*n) (reject : m.eval x [] t = some false)
    (p : Nat) (hp : p ∈ boundaries k n) :
    2*margin k ≤ (wire m x t p).length := by
  apply Nat.le_of_not_gt
  intro short
  have lt := (boundary_spec scale hp).2.2.2
  have member : Budget.mk m t p ∈ population n k :=
    List.mem_flatMap.mpr ⟨m,(Control.mem_pool _ _).mpr cap,
      List.mem_flatMap.mpr ⟨t,List.mem_range.mpr soon,
        List.mem_map.mpr ⟨p,List.mem_range.mpr lt,rfl⟩⟩⟩
  exact typical (List.mem_flatMap.mpr ⟨_,member,brief_spec.mpr ⟨hx,hp,yes,reject,short⟩⟩)

end PvsNP.Cumulative
