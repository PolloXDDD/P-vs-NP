import PvsNP.Tree.Encoding

/-! Eliminación del certificado en este lenguaje particular. El formato
    siguiente describe todas las entradas, incluso las que no son árboles. -/
set_option autoImplicit false
namespace PvsNP.Tree.Deterministic

inductive Token where
  | push (b : Bool)
  | back (padding : Bool)
  | label (b : Bool)

def bits : Token → Bits
  | .push b => down b
  | .back b => [false, true, b]
  | .label b => mark b

def pack : List Token → Bits
  | [] => []
  | t :: ts => bits t ++ pack ts

def boundary (b : Bool) : Bits := [true, true, b]

theorem bits_length (t : Token) : (bits t).length = 3 := by cases t <;> rfl

@[simp] theorem pack_length (ts : List Token) : (pack ts).length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [pack, List.length_append, bits_length, ih, List.length_cons]; omega

theorem split_input (x : Bits) :
    (∃ ts : List Token, ∃ b : Bool, ∃ y : Bits, x = pack ts ++ (boundary b ++ y)) ∨
    (∃ ts : List Token, ∃ z : Bits, z.length < 3 ∧ x = pack ts ++ z) := by
  match x with
  | [] => exact Or.inr ⟨[], [], by decide, rfl⟩
  | [a] => exact Or.inr ⟨[], [a], by simp, rfl⟩
  | [a,b] => exact Or.inr ⟨[], [a,b], by simp, rfl⟩
  | a :: b :: c :: rest =>
    by_cases h : a = true ∧ b = true
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨[], c, rest, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : Token, bits t = [a,b,c] := by
      cases a <;> cases b
      · exact ⟨.push c, rfl⟩
      · exact ⟨.back c, rfl⟩
      · exact ⟨.label c, rfl⟩
      · exact (h ⟨rfl, rfl⟩).elim
    rcases split_input rest with ⟨ts,d,y,e⟩ | ⟨ts,z,hz,e⟩
    · exact Or.inl ⟨t :: ts, d, y, by rw [pack, ht, List.append_assoc, e]; rfl⟩
    · exact Or.inr ⟨t :: ts, z, hz, by rw [pack, ht, List.append_assoc, e]; rfl⟩
termination_by x.length

/-- Especificación determinista en términos de la ruta actual. -/
def Found (s y : Bits) : List Token → Prop
  | [] => False
  | .push b :: ts => Found (b :: s) y ts
  | .back _ :: ts => Found s.tail y ts
  | .label b :: ts => Found s y ts ∨ (b = true ∧ s = y)

theorem back_step (f b : Bool) (s z : Bits) :
    Accept f s (bits (.back b) ++ z) ↔ Accept f (if f then s else s.tail) z := by
  cases f <;> rfl

theorem locked_pack (ts : List Token) (s z : Bits) :
    Accept true s (pack ts ++ z) ↔ Accept true s z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [pack, List.append_assoc]
    cases t with
    | push b => rw [bits, frozen_down, ih]
    | back b => rw [back_step]; exact ih
    | label b => rw [bits, mark_step, ih]; exact ⟨fun h => h.elim id And.right, Or.inl⟩

theorem locked_boundary (s y : Bits) (b : Bool) :
    Accept true s (boundary b ++ y) ↔ s = y := by
  constructor
  · rintro ⟨w, h⟩; exact eq_of_beq (show (s == y) = true from h)
  · rintro rfl; exact ⟨[], show (s == s) = true by simp⟩

theorem accept_iff_found (ts : List Token) (s y : Bits) (b : Bool) :
    Accept false s (pack ts ++ (boundary b ++ y)) ↔ Found s y ts := by
  induction ts generalizing s with
  | nil =>
    constructor
    · rintro ⟨w, h⟩; exact Bool.false_ne_true h
    · intro h; exact False.elim h
  | cons t ts ih =>
    rw [pack, List.append_assoc]
    cases t with
    | push a => rw [bits, accept_down, ih, Found]
    | back a => rw [back_step, ih, Found]; rfl
    | label a => rw [bits, mark_step, ih, locked_pack, locked_boundary, Found]

theorem short_reject (s z : Bits) (f : Bool) (h : z.length < 3) : ¬ Accept f s z := by
  rintro ⟨w, yes⟩
  match z with
  | [] => exact Bool.false_ne_true yes
  | [b] => cases b <;> exact Bool.false_ne_true yes
  | [a,b] => cases a <;> cases b <;> exact Bool.false_ne_true yes
  | _ :: _ :: _ :: _ => simp at h; omega

theorem missing_boundary (ts : List Token) (s z : Bits) (hz : z.length < 3) :
    ¬ Accept false s (pack ts ++ z) := by
  induction ts generalizing s with
  | nil => exact short_reject s z false hz
  | cons t ts ih =>
    rw [pack, List.append_assoc]
    cases t with
    | push a => rw [bits, accept_down]; exact ih _
    | back a => rw [back_step]; exact ih _
    | label a =>
      rw [bits, mark_step, locked_pack]
      exact fun h => h.elim (ih _) fun p => short_reject s z true hz p.2

/-- La consulta se guarda al revés. El bit indica que la ruta ya recorrida
    es un prefijo de la consulta almacenada. -/
def agrees (q : Bits) : Bits → Bool
  | [] => true
  | b :: s => agrees q s && q[s.length]? == some b

theorem agrees_iff (q s : Bits) : agrees q s = true ↔ s.reverse = q.take s.length := by
  induction s with
  | nil => simp [agrees]
  | cons b s ih =>
    rw [agrees, Bool.and_eq_true, beq_iff_eq, ih, List.length_cons, List.reverse_cons,
      List.take_add_one]
    cases h : q[s.length]? with
    | none =>
      have le := List.getElem?_eq_none_iff.mp h
      simp only [Option.toList_none, List.append_nil]
      constructor
      · rintro ⟨_, e⟩; cases e
      · intro e
        have hlen := congrArg List.length e
        simp at hlen
        omega
    | some a =>
      simp only [Option.toList_some, Option.some.injEq]
      constructor
      · rintro ⟨e, rfl⟩; rw [e]
      · intro e
        obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
        have l : s.reverse.length = (q.take s.length).length := by simp; omega
        obtain ⟨he, hlast⟩ := List.append_inj e l
        exact ⟨he, (List.cons.inj hlast).1.symm⟩

theorem match_iff (y s : Bits) :
    (agrees y.reverse s = true ∧ y.reverse[s.length]? = none) ↔ s = y := by
  rw [agrees_iff, List.getElem?_eq_none_iff]
  constructor
  · rintro ⟨e, le⟩
    rw [List.take_of_length_le le] at e
    exact List.reverse_inj.mp e
  · rintro rfl
    exact ⟨(List.take_of_length_le (by simp)).symm, by simp⟩

end PvsNP.Tree.Deterministic
