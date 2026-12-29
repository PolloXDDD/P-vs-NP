import PvsNP.Tree.Family

/-! Con prefijos compartidos, la diferencia temporal es proporcional a n. -/
set_option autoImplicit false
namespace PvsNP.Tree
open Locality

def Answers (m : Machine) (x : Bits) (fuel : Nat) : Prop :=
  ∃ b, m.eval x [] fuel = some b ∧ (language x ↔ b = true)

theorem Answers.mono {m : Machine} {x : Bits} {a b : Nat}
    (h : Answers m x a) (hle : a ≤ b) : Answers m x b := by
  obtain ⟨v, hv, ok⟩ := h
  exact ⟨v, m.run_mono x [] hle _ v hv, ok⟩

def Covers (m : Machine) (k r : Nat) : Prop :=
  ∀ t ∈ forest k, ∀ p : Bits, p.length = k →
    Answers m (code t ++ query p) (prefixSize k + r)

theorem Covers.injective {m : Machine} {k r : Nat} (h : Covers m k r)
    {a b : Data} (ha : a ∈ forest k) (hb : b ∈ forest k)
    (e : observe m r (code a) = observe m r (code b)) : a = b := by
  apply distinguish ha hb
  intro p hp
  have la := code_length ha
  have lb := code_length hb
  have eq := same_answer m (la.trans lb.symm) e (query p)
  rw [la, lb] at eq
  obtain ⟨x, hx, okx⟩ := h a ha p hp
  obtain ⟨y, hy, oky⟩ := h b hb p hp
  have xy := Option.some.inj (hx.symm.trans (eq.trans hy))
  rw [← membership, ← membership, okx, oky, xy]

theorem Covers.capacity_required {m : Machine} {k r : Nat} (h : Covers m k r) :
    2^(2^k) ≤ capacity m.q (prefixSize k) r := by
  let view := fun t => observe m r (code t)
  have nd : ((forest k).map view).Nodup := Lookup.map_unique (forest_nodup _)
    fun _ ha _ hb => h.injective ha hb
  have sub : (forest k).map view ⊆ views m.q (prefixSize k) r := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    rw [← code_length ht]
    exact mem_views _ _ _
  simpa only [List.length_map, forest_length, views_length] using nd.length_le_of_subset sub

theorem capacity_bound {q k : Nat} (hq : q ≤ 2^k) (r : Nat) :
    capacity q (prefixSize k) r ≤ 2^(2*k+8*r+10) := by
  have pos := Nat.one_le_pow k 2 (by decide)
  have slots : 2 * prefixSize k + 1 ≤ 2^(k+5) := by
    rw [Nat.pow_add]; unfold prefixSize; omega
  have cells : 3^(4*r+2) ≤ 2^(8*r+4) := by
    rw [show 8*r+4 = 2*(4*r+2) by omega, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have main : q * ((2 * prefixSize k + 1) * 3^(4*r+2)) ≤ 2^(2*k+8*r+9) := by
    rw [show 2*k+8*r+9 = k+((k+5)+(8*r+4)) by omega, Nat.pow_add 2 k, Nat.pow_add 2 (k+5)]
    exact Nat.mul_le_mul hq (Nat.mul_le_mul slots cells)
  have big := Nat.lt_two_pow_self (n := 2*k+8*r+9)
  unfold capacity
  rw [Nat.pow_succ 2 (2*k+8*r+9)]
  omega

theorem Covers.cost {m : Machine} {k r : Nat} (h : Covers m k r) (hq : m.q ≤ 2^k) :
    2^k ≤ 2*k + 8*r + 10 := by
  have le := Nat.le_trans h.capacity_required (capacity_bound hq r)
  exact Nat.le_of_not_gt fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) bad) le

theorem growth (k : Nat) (hk : 12 ≤ k) : 162*k + 560 < 2^k := by
  induction hk with
  | refl => decide
  | @step k hk ih => rw [Nat.pow_succ]; omega

theorem not_covers (m : Machine) (k : Nat) (hk : 12 ≤ k) (hq : m.q ≤ 2^k) :
    ¬ Covers m k (k + 3 + inputSize k / 128) := by
  intro h
  have need := h.cost hq
  have large := growth k hk
  unfold inputSize prefixSize at need
  omega

theorem hard_query (m : Machine) (k : Nat) (hk : 12 ≤ k) (hq : m.q ≤ 2^k) :
    ∃ t ∈ forest k, ∃ p : Bits, p.length = k ∧
      ¬ Answers m (code t ++ query p) (inputSize k + inputSize k / 128) := by
  apply Classical.byContradiction
  intro none
  apply not_covers m k hk hq
  intro t ht p hp
  rw [← Nat.add_assoc]
  exact Classical.byContradiction fun bad => none ⟨t, ht, p, hp, bad⟩

theorem hard_input (m : Machine) (k : Nat) (hk : 12 ≤ k) (hq : m.q ≤ 2^k) :
    ∃ x : Bits, x.length = inputSize k ∧ ¬ Answers m x (x.length + x.length / 128) := by
  obtain ⟨t, ht, p, hp, bad⟩ := hard_query m k hk hq
  have len : (code t ++ query p).length = inputSize k := by
    rw [List.length_append, code_length ht, query_length, hp]; rfl
  exact ⟨_, len, by rw [len]; exact bad⟩

theorem infinitely_often (m : Machine) (n₀ : Nat) :
    ∃ x : Bits, n₀ ≤ x.length ∧ ¬ Answers m x (x.length + x.length / 128) := by
  let k := 12 + m.q + n₀
  have many := Nat.lt_two_pow_self (n := k)
  obtain ⟨x, len, bad⟩ := hard_input m k (by unfold k; omega) (by unfold k at *; omega)
  exact ⟨x, by rw [len, inputSize]; unfold k; omega, bad⟩

/-- Dentro del mismo modelo, el verificador consume a lo sumo n+1
    transiciones y ningún decisor acierta siempre en n+⌊n/128⌋. -/
theorem separation_at_fixed_rate :
    (∃ v, Verifies v linear linear language ∧
      ∀ x w : Bits, ∃ b, v.eval x w (x.length + 1) = some b) ∧
    ∀ m : Machine, ∀ n₀, ∃ x : Bits, n₀ ≤ x.length ∧
      ¬ Answers m x (x.length + x.length / 128) :=
  ⟨⟨verifier, verifies, fun x w => ⟨_, eval_scan x w⟩⟩, infinitely_often⟩

end PvsNP.Tree
