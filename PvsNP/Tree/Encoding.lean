import PvsNP.Tree.Verifier

/-! Semántica independiente de los árboles completos o no completos. -/
set_option autoImplicit false
namespace PvsNP.Tree
open Stage

inductive Data where
  | tip (b : Bool)
  | fork (left right : Data)
  deriving Repr

def Path : Data → Bits → Prop
  | .tip b, [] => b = true
  | .tip _, _ :: _ => False
  | .fork _ _, [] => False
  | .fork a _, false :: xs => Path a xs
  | .fork _ b, true :: xs => Path b xs

def down (b : Bool) : Bits := [false, false, b]
def up : Bits := [false, true, false]
def mark (b : Bool) : Bits := [true, false, b]
def stop : Bits := [true, true, false]

def code : Data → Bits
  | .tip b => mark b
  | .fork a b => down false ++ code a ++ up ++ down true ++ code b ++ up

def query (xs : Bits) : Bits := stop ++ xs.reverse

@[simp] theorem query_length (xs : Bits) : (query xs).length = xs.length + 3 := by
  simp [query, stop]

def Accept (f : Bool) (stack x : Bits) : Prop := ∃ w, scan f start w stack x = true

variable (b : Bool) (s z : Bits)

theorem accept_down :
    Accept false s (down b ++ z) ↔ Accept false (b :: s) z := Iff.rfl

theorem accept_up : Accept false s (up ++ z) ↔ Accept false s.tail z := Iff.rfl

theorem frozen_down : Accept true s (down b ++ z) ↔ Accept true s z := Iff.rfl
theorem frozen_up : Accept true s (up ++ z) ↔ Accept true s z := Iff.rfl

theorem mark_step (f : Bool) :
    Accept f s (mark b ++ z) ↔
    Accept f s z ∨ (b = true ∧ Accept true s z) := by
  constructor
  · rintro ⟨w, yes⟩
    change scan (f || (b && w.head? == some true)) start w.tail s z = true at yes
    cases e : (b && w.head? == some true) with
    | false => rw [e, Bool.or_false] at yes; exact Or.inl ⟨_, yes⟩
    | true =>
      rw [e, Bool.or_true] at yes
      exact Or.inr ⟨(Bool.and_eq_true _ _ |>.mp e).1, _, yes⟩
  · rintro (⟨w, yes⟩ | ⟨rfl, w, yes⟩)
    · refine ⟨false :: w, ?_⟩
      cases b <;> cases f <;> exact yes
    · refine ⟨true :: w, ?_⟩
      cases f <;> exact yes

theorem frozen_code (t : Data) : Accept true s (code t ++ z) ↔ Accept true s z := by
  induction t generalizing z with
  | tip b => rw [code, mark_step]; exact ⟨fun h => h.elim id And.right, Or.inl⟩
  | fork a b ha hb =>
    simp only [code, List.append_assoc, frozen_down, frozen_up, ha, hb]

theorem accept_code (t : Data) :
    Accept false s (code t ++ z) ↔
      Accept false s z ∨ ∃ p : Bits, Path t p ∧ Accept true (p.reverse ++ s) z := by
  induction t generalizing s z with
  | tip b =>
    rw [code, mark_step]
    constructor
    · rintro (h | ⟨hb, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨[], hb, h⟩
    · rintro (h | ⟨p, hp, h⟩)
      · exact Or.inl h
      · cases p with
        | nil => exact Or.inr ⟨hp, h⟩
        | cons => exact False.elim hp
  | fork a b ha hb =>
    simp only [code, List.append_assoc, accept_down, ha, hb, accept_up, List.tail_cons,
      frozen_up, frozen_down, frozen_code]
    constructor
    · rintro ((h | ⟨p, hp, h⟩) | ⟨p, hp, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨true :: p, hp, by simpa using h⟩
      · exact Or.inr ⟨false :: p, hp, by simpa using h⟩
    · rintro (h | ⟨p, hp, h⟩)
      · exact Or.inl (Or.inl h)
      · cases p with
        | nil => exact False.elim hp
        | cons v p =>
          cases v with
          | false => exact Or.inr ⟨p, hp, by simpa using h⟩
          | true => exact Or.inl (Or.inr ⟨p, hp, by simpa using h⟩)

theorem frozen_query (p : Bits) :
    Accept true s (query p) ↔ s = p.reverse := by
  constructor
  · rintro ⟨w, hw⟩
    exact eq_of_beq (show (s == p.reverse) = true from hw)
  · intro h; subst s; exact ⟨[], show (p.reverse == p.reverse) = true by simp⟩

theorem unanswered (p : Bits) : ¬ Accept false s (query p) := by
  rintro ⟨w, hw⟩
  exact Bool.false_ne_true hw

/-- Una consulta sigue la rama izquierda en cero y la derecha en uno.
    Debe terminar exactamente en una hoja marcada. -/
theorem membership (t : Data) (p : Bits) :
    language (code t ++ query p) ↔ Path t p := by
  change Accept false [] (code t ++ query p) ↔ _
  rw [accept_code, or_iff_right (unanswered _ _)]
  constructor
  · rintro ⟨q, hq, yes⟩
    have e := (frozen_query _ _).mp yes
    have eq : q = p := by simpa using congrArg List.reverse e
    exact eq ▸ hq
  · intro hp
    exact ⟨p, hp, (frozen_query _ _).mpr (List.append_nil _)⟩

end PvsNP.Tree
