import PvsNP.Compactness

/-! Qué se pierde al eliminar la cota uniforme sobre el número de estados. -/

set_option autoImplicit false
namespace PvsNP

def linear : Bound := ⟨1, 1⟩

@[simp] theorem linear_at (n : Nat) : linear.atSize n = n + 1 := by
  simp [linear, Bound.atSize]

theorem load_append (u v : Bits) : load (u ++ v) u.length = v.head? := by
  simp [load, show ¬ (u.length : Int) < 0 by omega, List.getElem?_append_right, List.head?_eq_getElem?]

namespace Prefix

/-- Palabras de longitud a lo sumo n, incluida la palabra vacía. -/
def words : Nat → List Bits
  | 0 => [[]]
  | n + 1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

theorem mem_words (x : Bits) (n : Nat) : x ∈ words n ↔ x.length ≤ n := by
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons b xs => cases b <;> simp [words, ih]

theorem words_length (n : Nat) : (words n).length + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [words, List.length_cons, List.length_append, List.length_map]
    rw [Nat.pow_succ _ (n+1), ← ih]
    omega

def code (n : Nat) (u : Bits) : Fin ((words n).length + 1) :=
  ⟨(words n).idxOf u, Nat.lt_succ_of_le List.idxOf_le_length⟩

def readState (n : Nat) (s : Fin ((words n).length + 1)) : Bits :=
  (words n).getD s.val []

theorem read_code {u : Bits} {n : Nat} (hu : u.length ≤ n) :
    readState n (code n u) = u := by
  have seen := List.idxOf_lt_length_iff.mpr ((mem_words u n).mpr hu)
  simp [readState, code, List.getElem?_eq_getElem seen, List.getElem_idxOf seen]

/-- La tabla almacena el prefijo ya leído. Al exceder el límite rechaza. -/
abbrev machine (n : Nat) (answer : Bits → Bool) : Machine where
  q := (words n).length + 1
  start := code n []
  transition := fun s a _ _ =>
    let u := readState n s
    match a with
    | none => .halt (answer u)
    | some b =>
      if u.length < n then .step (code n (u ++ [b])) none .right .stay .stay
      else .halt false

theorem run (n : Nat) (f : Bits → Bool) (u v : Bits) (c : Config (machine n f).q)
    (hu : u.length ≤ n) (hs : c.state = code n u) (hi : c.input = u.length) :
    (machine n f).run (u ++ v) [] (v.length + 1) c =
      some (if (u ++ v).length ≤ n then f (u ++ v) else false) := by
  induction v generalizing u c with
  | nil =>
    rw [Machine.run, hi, load_append, hs]
    simp [read_code hu, hu]
  | cons b v ih =>
    rw [Machine.run, hi, load_append, hs]
    by_cases h : u.length < n
    · have h' : (u ++ [b]).length ≤ n := by simp; omega
      let d := c.advance (code n (u ++ [b])) none .right .stay .stay
      have hd : d.input = (↑(u ++ [b]).length : Int) := by
        simp [d, Config.advance, Move.apply, hi]
      have step := ih (u ++ [b]) d h' rfl hd
      simp only [List.append_assoc, List.cons_append, List.nil_append] at step
      simpa only [machine, read_code hu, h, ite_true, List.head?_cons, List.length_cons, d] using step
    · have out : ¬ (u ++ b :: v).length ≤ n := by simp; omega
      simp only [read_code hu, h, ite_false, List.head?_cons, out]

theorem eval (n : Nat) (f : Bits → Bool) (x : Bits) :
    (machine n f).eval x [] (x.length + 1) =
      some (if x.length ≤ n then f x else false) :=
  run n f [] x { state := code n [] } (Nat.zero_le _) rfl rfl

def truncate (L : Language) (n : Nat) : Language := fun x => x.length ≤ n ∧ L x

/-- Para cada ventana se puede ajustar hasta un lenguaje arbitrario.
    La tabla depende de la ventana y puede tener tamaño exponencial. -/
theorem interpolation (L : Language) (n : Nat) :
    ∃ m : Machine, m.q = 2 ^ (n + 1) ∧ Decides m linear (truncate L n) ∧
      Fits m linear L n := by
  classical
  let f := fun x => decide (L x)
  refine ⟨machine n f, words_length n, ?_, ?_⟩
  · intro x
    rw [linear_at, eval]
    refine ⟨_, rfl, ?_⟩
    by_cases h : x.length ≤ n <;> simp [truncate, h, f]
  · intro x hx
    unfold CorrectAt
    simp only [linear_at, eval, hx, ite_true]
    exact ⟨_, rfl, by simp [f]⟩

theorem truncate_in_p (L : Language) (n : Nat) : InP (truncate L n) := by
  obtain ⟨m, _, h, _⟩ := interpolation L n
  exact ⟨m, linear, h⟩

/-- Toda propiedad certificable por un conjunto finito de valores del
lenguaje y que excluya a P es vacía. -/
theorem no_finite_separator (property : Language → Prop)
    (locality : ∀ L, property L → ∃ xs : List Bits, ∀ K : Language,
      (∀ x ∈ xs, L x ↔ K x) → property K)
    (sound : ∀ L, property L → ¬ InP L) (L : Language) : ¬ property L := by
  intro h
  obtain ⟨xs, hh⟩ := locality L h
  have agrees : ∀ x ∈ xs, L x ↔ truncate L (maxLength xs) x :=
    fun _ hx => ⟨fun v => ⟨length_le_maxLength hx, v⟩, And.right⟩
  exact sound _ (hh _ agrees) (truncate_in_p L _)

end Prefix
end PvsNP
