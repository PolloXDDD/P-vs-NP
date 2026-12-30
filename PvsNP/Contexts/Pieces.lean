import PvsNP.Contexts.Code

/-!
A row consists of arbitrarily many pieces. A comparison may insert
the same arbitrary contexts before, between and after two rows.
Split long pieces into chunks to charge by total length without
assuming that the pieces have equal lengths.
-/
set_option autoImplicit false
namespace PvsNP.Contexts
open CNF

def weave : List Bits → List Bits → Bits
  | [], us => us.flatten
  | x::xs, us => us.headD [] ++ x ++ weave xs us.tail

def Apart (xs ys : List Bits) : Prop :=
  ∃ us, ¬ (LanguageOfCNF (weave xs us) ↔ LanguageOfCNF (weave ys us))

theorem Equivalent.append {x y x' y' : Bits} (first : Equivalent x y) (last : Equivalent x' y') :
    Equivalent (x ++ x') (y ++ y') := by
  intro u z
  have a := first u (x' ++ z)
  have b := last (u ++ y) z
  simp only [List.append_assoc] at a b ⊢
  exact a.trans b

namespace Book
variable {B : Nat} (a : Book B)

/-- A continuation bit distinguishes internal chunk ends from piece ends. -/
def piece (b : Book B) (hb : 0 < B) (x : Bits) : Bits :=
  if B < x.length then true :: (b.inspect 3 (x.take B) ++ piece b hb (x.drop B))
  else false :: b.inspect 3 x
termination_by x.length
decreasing_by rw [List.length_drop]; omega

theorem piece_ne (hb : 0 < B) (x z : Bits) : a.piece hb x ++ z ≠ [] := by
  rw [piece]
  split <;> simp

theorem piece_size (hb : 0 < B) (x : Bits) :
    (a.piece hb x).length ≤ (a.cost+1) * (x.length/B+1) := by
  rw [piece]
  split
  next long =>
    have tail := piece_size hb (x.drop B)
    rw [List.length_drop] at tail
    rw [List.length_cons,List.length_append,a.code_length (List.length_take_le ..),
      Nat.div_eq_sub_div hb (Nat.le_of_lt long),Nat.mul_succ _ (_+1)]
    omega
  next short =>
    rw [List.length_cons,a.code_length (Nat.le_of_not_gt short)]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
termination_by x.length
decreasing_by rw [List.length_drop]; omega

theorem piece_prefix (hb : 0 < B) {x y r s : Bits}
    (eq : a.piece hb x ++ r = a.piece hb y ++ s) : Equivalent x y ∧ r = s := by
  conv at eq => lhs; rw [piece]
  conv at eq => rhs; rw [piece]
  split at eq <;> split at eq
  next hx hy =>
    simp only [List.cons_append,List.cons.injEq,true_and,List.append_assoc] at eq
    obtain ⟨front,rest⟩ := a.code_prefix (List.length_take_le ..) (List.length_take_le ..) eq
    obtain ⟨back,last⟩ := piece_prefix hb rest
    exact ⟨by simpa only [List.take_append_drop] using front.append back,last⟩
  · simp at eq
  · simp at eq
  next hx hy =>
    exact a.code_prefix (Nat.le_of_not_gt hx) (Nat.le_of_not_gt hy) (List.cons.inj eq).2
termination_by x.length
decreasing_by rw [List.length_drop]; omega

def row (hb : 0 < B) (xs : List Bits) := xs.flatMap (a.piece hb)

theorem row_size (hb : 0 < B) (xs : List Bits) :
    (a.row hb xs).length ≤ (a.cost+1) * (xs.flatten.length/B + xs.length) := by
  unfold row
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.flatten_cons,List.length_append,List.length_cons]
    apply Nat.le_trans (Nat.add_le_add (a.piece_size hb x) ih)
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by
      have := Nat.div_add_div_le_add_div (x := x.length) (y := xs.flatten.length) (z := B)
      omega)

theorem row_eq (hb : 0 < B) {xs ys : List Bits} (eq : a.row hb xs = a.row hb ys)
    (u : Bits) (us : List Bits) :
    LanguageOfCNF (u ++ weave xs us) ↔ LanguageOfCNF (u ++ weave ys us) := by
  unfold row at eq
  induction xs generalizing ys u us with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (a.piece_ne hb y _ eq.symm)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (a.piece_ne hb x _ eq)
    | cons y ys =>
      rw [List.flatMap_cons,List.flatMap_cons] at eq
      obtain ⟨same,tail⟩ := a.piece_prefix hb eq
      have first := same (u ++ us.headD []) (weave xs us.tail)
      have rest := ih tail (u ++ us.headD [] ++ y) us.tail
      simp only [weave,List.append_assoc] at first rest ⊢
      exact first.trans rest

theorem inseparable (hb : 0 < B) {xs ys : List Bits} (eq : a.row hb xs = a.row hb ys) :
    ¬ Apart xs ys := by
  rintro ⟨us,ne⟩
  exact ne (a.row_eq hb eq [] us)

end Book
end PvsNP.Contexts
