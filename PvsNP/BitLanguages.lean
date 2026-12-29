import PvsNP.Obstructions
import PvsNP.Lookup.Verifier

/-!
Incluso con ejemplos arbitrariamente largos, el orden de los
cuantificadores sigue siendo imprescindible. Un lenguaje que lee UN bit
basta si se le permite depender de la cota de estados.
-/
set_option autoImplicit false
namespace PvsNP.BitLanguages
open Lookup (Reads reads_load)

def atBit (i : Nat) : Language := fun x => x[i]? = some true

abbrev selector (i : Nat) : Machine where
  q := i + 1
  start := ⟨i, Nat.lt_succ_self _⟩
  transition := fun s a _ _ =>
    match a with
    | none => .halt false
    | some b =>
      if s.val = 0 then .halt b
      else .step ⟨s.val-1, by omega⟩ none .right .stay .stay

theorem selector_run (i : Nat) (x y : Bits) (c : Config (i+1))
    (hi : Reads (load x) c.input y) :
    (selector i).run x [] (y.length + 1) c = some (y[c.state.val]? == some true) := by
  induction y generalizing c with
  | nil => rw [Machine.run, hi.head]; simp
  | cons a y ih =>
    rw [Machine.run, hi.head]
    cases e : c.state.val with
    | zero => cases a <;> simp [selector,e]
    | succ j =>
      have lt : j < i+1 := by omega
      have h := ih (c.advance ⟨j,lt⟩ none .right .stay .stay) hi.tail
      simpa [selector, e, Config.advance] using h

theorem selector_decides (i : Nat) : Decides (selector i) linear (atBit i) := by
  intro x
  rw [linear_at]
  exact ⟨_, selector_run i x x {state := (selector i).start} (reads_load _),
    by change x[i]? = some true ↔ (x[i]? == some true) = true; simp⟩

def oneBit (i n : Nat) : Bits := List.replicate i false ++ true :: List.replicate n false

theorem oneBit_spec (i j n : Nat) : atBit j (oneBit i n) ↔ j = i := by
  unfold atBit oneBit
  rw [List.getElem?_append, List.length_replicate]
  by_cases lt : j < i
  · simp [lt, Nat.ne_of_lt lt]
  · rw [ite_eq_right lt]
    cases e : j - i with
    | zero => simp [show j = i by omega]
    | succ k =>
      simp [List.getElem?_replicate, show j ≠ i by omega]

theorem distinct_tails {i j : Nat} (h : SameTail (atBit i) (atBit j)) : i = j := by
  obtain ⟨n, hn⟩ := h
  have ok := hn (oneBit i n) (by simp [oneBit]; omega)
  exact ((oneBit_spec i j n).mp (ok.mp ((oneBit_spec i i n).mpr rfl))).symm

theorem distinct_machines {F : Nat → Language}
    (different : ∀ i j, SameTail (F i) (F j) → i = j) {m : Machine} {p : Bound} {i j a b : Nat}
    (hi : TailDecides m p (F i) a) (hj : TailDecides m p (F j) b) : i = j := by
  apply different
  refine ⟨max a b, fun x hx => ?_⟩
  obtain ⟨u, hu, yu⟩ := hi x (by omega)
  obtain ⟨v, hv, yv⟩ := hj x (by omega)
  have e := Option.some.inj (hu.symm.trans hv)
  rw [yu, yv, e]

/-- Una familia infinita de lenguajes distintos incluso en entradas largas
    no cabe en un número fijo de estados con un reloj común. -/
theorem family_outside_pool (F : Nat → Language)
    (different : ∀ i j, SameTail (F i) (F j) → i = j) (r : Nat) (p : Bound) :
    ∃ i ≤ (Control.pool r).length, ∀ m : Machine, m.q ≤ r →
      ∀ n, ¬ TailDecides m p (F i) n := by
  classical
  let ms := Control.pool r
  let Candidate (i : Nat) (m : Machine) := m ∈ ms ∧ ∃ n, TailDecides m p (F i) n
  let pick := fun i => if h : ∃ m, Candidate i m then h.choose else selector i
  apply Classical.byContradiction
  intro all
  have good (i : Nat) (hi : i ≤ ms.length) : Candidate i (pick i) := by
    have h : ∃ m, Candidate i m := by
      apply Classical.byContradiction
      intro no
      exact all ⟨i, hi, fun m hm n tail => no ⟨m, (Control.mem_pool _ _).mpr hm, n, tail⟩⟩
    simp only [pick, h, dite_true]
    exact h.choose_spec
  let indices := List.range (ms.length+1)
  have fit (i : Nat) (hi : i ∈ indices) := good i (Nat.le_of_lt_succ (List.mem_range.mp hi))
  have nd : (indices.map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro i j hi hj ne e
    obtain ⟨_, n, h₁⟩ := fit i hi
    obtain ⟨_, t, h₂⟩ := fit j hj
    rw [e] at h₁
    exact ne (distinct_machines different h₁ h₂)
  have sub : indices.map pick ⊆ ms := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    exact (fit i hi).1
  have h := nd.length_le_of_subset sub
  simp [indices] at h
  omega

theorem unique_selector {m : Machine} {p : Bound} {i j a b : Nat}
    (hi : TailDecides m p (atBit i) a) (hj : TailDecides m p (atBit j) b) : i = j :=
  distinct_machines (F := atBit) (fun _ _ => distinct_tails) hi hj

/-- Para cualquier cota de estados y cualquier polinomio fijo, hay un bit
    que ninguna de esas máquinas decide en todas las entradas largas. -/
theorem outside_pool (r : Nat) (p : Bound) :
    ∃ i ≤ (Control.pool r).length, ∀ m : Machine, m.q ≤ r →
      ∀ n, ¬ TailDecides m p (atBit i) n :=
  family_outside_pool atBit (fun _ _ => distinct_tails) r p

theorem reversed_long_tests (r : Nat) :
    ∃ i, Decides (selector i) linear (atBit i) ∧ InNP (atBit i) ∧ Defeats (atBit i) r := by
  obtain ⟨i, _, fail⟩ := outside_pool r (budget r)
  exact ⟨i, selector_decides i, p_subset_np ⟨_, _, selector_decides i⟩,
    (defeats_iff _ _).mpr fail⟩

end PvsNP.BitLanguages
