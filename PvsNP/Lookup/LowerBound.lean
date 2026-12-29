import PvsNP.Lookup.Family

/-!
El principio del palomar se aplica a las vistas, no a las configuraciones
completas. Una cinta de trabajo ilimitada solo puede aportar los símbolos
que el cabezal tenga tiempo de visitar.
-/

set_option autoImplicit false
namespace PvsNP.Lookup
open Locality

def Answers (m : Machine) (x : Bits) (fuel : Nat) : Prop :=
  ∃ b, m.eval x [] fuel = some b ∧ (language x ↔ b = true)

theorem Answers.mono {m : Machine} {x : Bits} {a b : Nat}
    (h : Answers m x a) (hle : a ≤ b) : Answers m x b := by
  obtain ⟨v, hv, ok⟩ := h
  exact ⟨v, m.run_mono x [] hle _ v hv, ok⟩

/-- Se prueban únicamente estas entradas bien formadas. No se supone
    que la máquina se comporte bien fuera de esta familia. -/
def Covers (m : Machine) (k r : Nat) : Prop :=
  ∀ xs : Bits, xs.length = 2^k → ∀ key ∈ vectors k,
    Answers m (dictionary k xs ++ query (true :: key)) (prefixSize k + r)

theorem Covers.injective {m : Machine} {k r : Nat} (h : Covers m k r)
    {xs ys : Bits} (hx : xs.length = 2^k) (hy : ys.length = 2^k)
    (e : observe m r (dictionary k xs) = observe m r (dictionary k ys)) :
    xs = ys := by
  apply distinguish hx hy
  intro key hk
  have lx := dictionary_length hx
  have ly := dictionary_length hy
  have eq := same_answer m (lx.trans ly.symm) e (query (true :: key))
  rw [lx, ly] at eq
  obtain ⟨a, ha, okx⟩ := h xs hx key hk
  obtain ⟨b, hb, oky⟩ := h ys hy key hk
  have ab := Option.some.inj (ha.symm.trans (eq.trans hb))
  rw [okx, oky, ab]

theorem Covers.capacity_required {m : Machine} {k r : Nat} (h : Covers m k r) :
    2^(2^k) ≤ capacity m.q (prefixSize k) r := by
  let f := fun xs => observe m r (dictionary k xs)
  have nodup : ((vectors (2^k)).map f).Nodup :=
    map_unique (vectors_nodup _) fun xs hx ys hy =>
      h.injective ((mem_vectors _ _).mp hx) ((mem_vectors _ _).mp hy)
  have sub : (vectors (2^k)).map f ⊆ views m.q (prefixSize k) r := by
    intro v hv
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hv
    have len := dictionary_length ((mem_vectors xs (2^k)).mp hx)
    rw [← len]
    exact mem_views _ _ _
  simpa only [List.length_map, vectors_length, views_length] using
    nodup.length_le_of_subset sub

theorem positions_bound (k : Nat) : 2 * prefixSize k + 1 ≤ 2 ^ (2*k + 4) := by
  have h : 2*k + 4 ≤ 2^(k+2) := by
    have ht := Nat.lt_two_pow_self (n := k)
    rw [Nat.pow_add]
    omega
  have hh : prefixSize k ≤ 2^(2*k+2) := by
    rw [show 2*k + 2 = (k+2) + k by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ h
  have pos := Nat.one_le_pow (2*k+2) 2 (by decide)
  rw [show 2*k + 4 = (2*k + 2) + 2 by omega, Nat.pow_add]
  omega

theorem capacity_bound (q k r : Nat) :
    capacity q (prefixSize k) r ≤ 2^(q + 2*k + 8*r + 9) := by
  have w : 3^(4*r+2) ≤ 2^(8*r+4) := by
    rw [show 8*r+4 = 2*(4*r+2) by omega, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have e : q * ((2 * prefixSize k + 1) * 3^(4*r+2)) ≤ 2^(q+2*k+8*r+8) := by
    rw [show q+2*k+8*r+8 = q+((2*k+4)+(8*r+4)) by omega, Nat.pow_add 2 q,
      Nat.pow_add 2 (2*k+4)]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.mul_le_mul (positions_bound k) w)
  have pos := Nat.lt_two_pow_self (n := q+2*k+8*r+8)
  unfold capacity
  rw [Nat.pow_succ 2 (q+2*k+8*r+8)]
  omega

/-- Precio de distinguir todos los diccionarios del nivel k. -/
theorem Covers.cost {m : Machine} {k r : Nat} (h : Covers m k r) :
    2^k ≤ m.q + 2*k + 8*r + 9 := by
  have le := Nat.le_trans h.capacity_required (capacity_bound _ _ _)
  exact Nat.le_of_not_gt fun bad => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) bad) le

def inputSize (k : Nat) : Nat := prefixSize k + (k + 3)
def extra (k : Nat) : Nat := 2^k / 16

theorem growth (k : Nat) (hk : 10 ≤ k) : 4 * (10*k + 33) < 2^k := by
  induction hk with
  | refl => decide
  | @step k hk ih =>
    rw [Nat.pow_succ]
    omega

theorem not_covers (m : Machine) (k : Nat) (hk : 10 ≤ k) (hq : 4*m.q ≤ 2^k) :
    ¬ Covers m k (k + 3 + extra k) := by
  intro h
  have necessary := h.cost
  have large := growth k hk
  unfold extra at necessary
  omega

/-- Para cada tamaño admisible hay una consulta concreta que la máquina
    no resuelve con n + 2^k/16 pasos. -/
theorem hard_query (m : Machine) (k : Nat) (hk : 10 ≤ k) (hq : 4*m.q ≤ 2^k) :
    ∃ xs : Bits, xs.length = 2^k ∧ ∃ key ∈ vectors k,
      ¬ Answers m (dictionary k xs ++ query (true :: key)) (inputSize k + extra k) := by
  apply Classical.byContradiction
  intro no
  apply not_covers m k hk hq
  intro xs hx key hy
  rw [← Nat.add_assoc]
  exact Classical.byContradiction fun bad => no ⟨xs, hx, key, hy, bad⟩

theorem hard_input (m : Machine) (k : Nat) (hk : 10 ≤ k) (hq : 4*m.q ≤ 2^k) :
    ∃ x : Bits, x.length = inputSize k ∧ ¬ Answers m x (x.length + extra k) := by
  obtain ⟨xs, hx, key, hy, bad⟩ := hard_query m k hk hq
  have len : (dictionary k xs ++ query (true :: key)).length = inputSize k := by
    rw [List.length_append, dictionary_length hx, length_query, List.length_cons,
      (mem_vectors _ _).mp hy]
    rfl
  exact ⟨_, len, by rw [len]; exact bad⟩


/-- Ninguna constante aditiva basta. Hay contraejemplos por encima
    de cualquier umbral de longitud exigido. -/
theorem no_constant_overhead (m : Machine) (c n₀ : Nat) :
    ∃ x : Bits, n₀ ≤ x.length ∧ ¬ Answers m x (x.length + c) := by
  let k := 10 + 4*m.q + 16*c + n₀
  have big := Nat.lt_two_pow_self (n := k)
  obtain ⟨x, hx, bad⟩ := hard_input m k (by unfold k; omega) (by unfold k at *; omega)
  have l : n₀ ≤ x.length := by rw [hx, inputSize]; unfold k; omega
  have count : 16*c ≤ 2^k := by unfold k at *; omega
  exact ⟨x, l, fun ok => bad (ok.mono (by unfold extra; omega))⟩

theorem no_decider_same_bound : ¬ ∃ m, Decides m linear language := by
  rintro ⟨m, h⟩
  obtain ⟨x, _, bad⟩ := no_constant_overhead m 1 0
  have ok := h x
  rw [linear_at] at ok
  exact bad ok

theorem same_bound_separation :
    (∃ v, Verifies v linear linear language ∧
      ∀ x w : Bits, ∃ b, v.eval x w (x.length + 1) = some b) ∧
    ¬ ∃ m, Decides m linear language :=
  ⟨⟨verifier, verifies, fun x w => ⟨_, eval_scan x w⟩⟩, no_decider_same_bound⟩

end PvsNP.Lookup
