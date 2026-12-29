import PvsNP.FiniteControl

/-!
Una versión finita del argumento de intersección de `exists_smul` de gln.
Para refutar una familia finita de candidatos basta un contraejemplo por
candidato. Las entradas y la propiedad que se exige pueden ser infinitas.
-/

set_option autoImplicit false
namespace PvsNP

section
variable {α β : Type}

/-- Elegimos como máximo una prueba fallida por candidato. -/
theorem finite_obstruction (candidates : List α) (ok : α → β → Prop)
    (fail : ∀ a ∈ candidates, ∃ x, ¬ ok a x) :
    ∃ tests : List β, tests.length ≤ candidates.length ∧
      ∀ a ∈ candidates, ∃ x ∈ tests, ¬ ok a x := by
  induction candidates with
  | nil => exact ⟨[], Nat.le_refl _, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a rest ih =>
    obtain ⟨x, hx⟩ := fail a List.mem_cons_self
    obtain ⟨tests, bound, bad⟩ := ih fun b hb => fail b (List.mem_cons_of_mem _ hb)
    refine ⟨x :: tests, Nat.succ_le_succ bound, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨y, hy, hbad⟩ := bad b h
      exact ⟨y, List.mem_cons_of_mem _ hy, hbad⟩

theorem finite_compactness (candidates : List α) (ok : α → β → Prop)
    (localFits : ∀ tests : List β, tests.length ≤ candidates.length →
      ∃ a ∈ candidates, ∀ x ∈ tests, ok a x) :
    ∃ a ∈ candidates, ∀ x, ok a x := by
  apply Classical.byContradiction
  intro h
  have fail : ∀ a ∈ candidates, ∃ x, ¬ ok a x :=
    fun a ha => Classical.not_forall.mp fun fits => h ⟨a, ha, fits⟩
  obtain ⟨tests, bound, bad⟩ := finite_obstruction candidates ok fail
  obtain ⟨a, ha, good⟩ := localFits tests bound
  obtain ⟨x, hx, hx'⟩ := bad a ha
  exact hx' (good x hx)

end

/-- Tanto agotar el tiempo como dar una respuesta errónea cuentan como fallo. -/
def CorrectAt (m : Machine) (p : Bound) (L : Language) (x : Bits) : Prop :=
  ∃ b, m.eval x [] (p.atSize x.length) = some b ∧ (L x ↔ b = true)

def Fits (m : Machine) (p : Bound) (L : Language) (n : Nat) : Prop :=
  ∀ x : Bits, x.length ≤ n → CorrectAt m p L x

def Restricted (L : Language) (s : Nat) (p : Bound) : Prop :=
  ∃ m : Machine, m.q ≤ s ∧ Decides m p L

def Misses (L : Language) (s : Nat) (p : Bound) (tests : List Bits) : Prop :=
  ∀ m : Machine, m.q ≤ s → ∃ x ∈ tests, ¬ CorrectAt m p L x

/-- Se conserva una única cota de tiempo y de estados para todas las muestras. -/
theorem restricted_iff_tests (L : Language) (s : Nat) (p : Bound) :
    Restricted L s p ↔
      ∀ tests : List Bits, tests.length ≤ (Control.pool s).length →
        ∃ m : Machine, m.q ≤ s ∧ ∀ x ∈ tests, CorrectAt m p L x := by
  constructor
  · rintro ⟨m, hs, h⟩ _ _
    exact ⟨m, hs, fun x _ => h x⟩
  · intro h
    obtain ⟨m, hm, fits⟩ := finite_compactness (Control.pool s)
      (fun m x => CorrectAt m p L x) fun tests ht => by
        obtain ⟨m, hs, ok⟩ := h tests ht
        exact ⟨m, (Control.mem_pool s m).mpr hs, ok⟩
    exact ⟨m, (Control.mem_pool s m).mp hm, fits⟩

theorem not_restricted_iff_misses (L : Language) (s : Nat) (p : Bound) :
    ¬ Restricted L s p ↔
      ∃ tests : List Bits, tests.length ≤ (Control.pool s).length ∧ Misses L s p tests := by
  constructor
  · intro h
    obtain ⟨tests, bound, bad⟩ := finite_obstruction (Control.pool s)
      (fun m x => CorrectAt m p L x) fun m hm =>
        Classical.not_forall.mp fun ok => h ⟨m, (Control.mem_pool s m).mp hm, ok⟩
    exact ⟨tests, bound, fun m hs => bad m ((Control.mem_pool s m).mpr hs)⟩
  · rintro ⟨tests, _, bad⟩ ⟨m, hs, good⟩
    obtain ⟨x, _, hx⟩ := bad m hs
    exact hx (good x)

def maxLength : List Bits → Nat
  | [] => 0
  | x :: xs => max x.length (maxLength xs)

theorem length_le_maxLength {x : Bits} {xs : List Bits} (hx : x ∈ xs) :
    x.length ≤ maxLength xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem restricted_iff_windows (L : Language) (s : Nat) (p : Bound) :
    Restricted L s p ↔ ∀ n, ∃ m : Machine, m.q ≤ s ∧ Fits m p L n := by
  constructor
  · rintro ⟨m, hs, h⟩ _
    exact ⟨m, hs, fun x _ => h x⟩
  · intro h
    apply (restricted_iff_tests L s p).mpr
    intro tests _
    obtain ⟨m, hs, fit⟩ := h (maxLength tests)
    exact ⟨m, hs, fun x hx => fit x (length_le_maxLength hx)⟩

/-- Un único índice domina simultáneamente estados, coeficiente y grado. -/
def budget (r : Nat) : Bound := ⟨r, r⟩

theorem dominated (p : Bound) {r : Nat} (hc : p.c ≤ r) (hk : p.k ≤ r) (n : Nat) :
    p.atSize n ≤ (budget r).atSize n :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hk)

theorem CorrectAt.weaken {m : Machine} {p p' : Bound} {L : Language} {x : Bits}
    (h : CorrectAt m p L x) (hle : p.atSize x.length ≤ p'.atSize x.length) :
    CorrectAt m p' L x := by
  obtain ⟨b, r, ok⟩ := h
  exact ⟨b, m.run_mono x [] hle _ b r, ok⟩

theorem inP_iff_restricted (L : Language) :
    InP L ↔ ∃ r, Restricted L r (budget r) := by
  constructor
  · rintro ⟨m, p, ok⟩
    let r := m.q + p.c + p.k
    refine ⟨r, m, by unfold r; omega, fun x => ?_⟩
    exact CorrectAt.weaken (ok x) (dominated p (r := r) (by unfold r; omega)
      (by unfold r; omega) _)
  · rintro ⟨r, m, _, ok⟩
    exact ⟨m, budget r, ok⟩

theorem inP_iff_uniform_windows (L : Language) :
    InP L ↔ ∃ r, ∀ n, ∃ m : Machine, m.q ≤ r ∧ Fits m (budget r) L n := by
  simp only [inP_iff_restricted, restricted_iff_windows]

/-- Para separar las clases hace falta el mismo lenguaje para todos los índices. -/
theorem separation_iff_obstructions :
    ¬ PEqualsNP ↔ ∃ L, InNP L ∧ ∀ r, ∃ tests : List Bits,
      tests.length ≤ (Control.pool r).length ∧ Misses L r (budget r) tests := by
  simp only [← not_restricted_iff_misses, ← not_exists, ← inP_iff_restricted]
  constructor
  · intro h
    apply Classical.byContradiction
    intro contra
    exact h fun L => ⟨p_subset_np, fun np => Classical.byContradiction fun hp =>
      contra ⟨L, np, hp⟩⟩
  · rintro ⟨L, np, hp⟩ eq
    exact hp ((eq L).mpr np)

end PvsNP
