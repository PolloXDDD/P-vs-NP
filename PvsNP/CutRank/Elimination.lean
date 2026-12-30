import Std

/-!
A finite rank witness for a sum of separated terms. A triangular
submatrix with nonzero diagonal forces at least one term per row.
The proof eliminates a term by cross multiplication, so it applies
over the integers as well as over fields of any characteristic.
-/
set_option autoImplicit false

namespace PvsNP.CutRank
open Lean.Grind

structure Term (X Y R : Type) where
  left : X → R
  right : Y → R

variable {X Y R I : Type} [CommRing R]

def NoZeroProducts (R : Type) [CommRing R] : Prop :=
  ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0

theorem integers : NoZeroProducts Int :=
  fun ha hb => Int.mul_ne_zero ha hb

theorem fields (K : Type) [Field K] : NoZeroProducts K :=
  fun ha hb h => (Field.of_mul_eq_zero h).elim ha hb

def value : List (Term X Y R) → X → Y → R
  | [], _, _ => 0
  | t::ts, x, y => t.left x * t.right y + value ts x y

theorem value_append (s t : List (Term X Y R)) (x : X) (y : Y) :
    value (s ++ t) x y = value s x y + value t x y := by
  induction s with
  | nil => rw [List.nil_append, value, Semiring.add_comm (0 : R), Semiring.add_zero]
  | cons u s ih => rw [List.cons_append, value, ih, value, Semiring.add_assoc]

theorem pivot {ts : List (Term X Y R)} {x : X} {y : Y}
    (nz : value ts x y ≠ 0) : ∃ p ∈ ts, p.left x ≠ 0 := by
  induction ts with
  | nil => exact False.elim (nz rfl)
  | cons t ts ih =>
    by_cases h : t.left x = 0
    · rw [value, h, Semiring.zero_mul, Semiring.add_comm (0 : R), Semiring.add_zero] at nz
      obtain ⟨p,hp,ne⟩ := ih nz
      exact ⟨p,List.mem_cons_of_mem _ hp,ne⟩
    · exact ⟨t,List.mem_cons_self ..,h⟩

def eliminate (x₀ : X) (p t : Term X Y R) : Term X Y R :=
  ⟨fun x => p.left x₀ * t.left x - p.left x * t.left x₀, t.right⟩

theorem eliminate_value (x₀ : X) (p : Term X Y R) (ts : List (Term X Y R))
    (x : X) (y : Y) :
    value (ts.map (eliminate x₀ p)) x y =
      p.left x₀ * value ts x y - p.left x * value ts x₀ y := by
  induction ts with
  | nil => simp only [List.map_nil, value]; grind
  | cons t ts ih =>
    rw [List.map_cons, value, ih, value, value]
    simp only [eliminate]
    grind

theorem eliminate_drop (x₀ : X) (p : Term X Y R) (s t : List (Term X Y R))
    (x : X) (y : Y) (zero : value (s ++ p::t) x₀ y = 0) :
    value ((s ++ t).map (eliminate x₀ p)) x y =
      p.left x₀ * value (s ++ p::t) x y := by
  rw [eliminate_value, value_append, value_append, value_append, value]
  rw [value_append, value] at zero
  grind

/-- Only the support of the matrix is specified. Values on and
    below the diagonal need not be equal or even have the same sign. -/
theorem triangular (domain : NoZeroProducts R) (is : List I)
    (row : I → X) (col : I → Y) (ts : List (Term X Y R))
    (diag : ∀ i ∈ is, value ts (row i) (col i) ≠ 0)
    (upper : is.Pairwise (fun i j => value ts (row i) (col j) = 0)) :
    is.length ≤ ts.length := by
  induction is generalizing ts with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp upper
    obtain ⟨p,hp,hx⟩ := pivot (diag i (List.mem_cons_self ..))
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hp
    let smaller := (s ++ t).map (eliminate (row i) p)
    have scale (j k : I) (hk : k ∈ is) :
        value smaller (row j) (col k) =
          p.left (row i) * value (s ++ p::t) (row j) (col k) :=
      eliminate_drop _ _ _ _ _ _ (first k hk)
    have bound : is.length ≤ smaller.length := by
      apply ih smaller
      · intro j hj
        rw [scale _ _ hj]
        exact domain hx (diag _ (List.mem_cons_of_mem _ hj))
      · refine List.Pairwise.imp_of_mem ?_ rest
        intro j k _ hk h
        rw [scale _ _ hk,h,Semiring.mul_zero]
    simp only [smaller,List.length_map,List.length_append,List.length_cons] at bound ⊢
    omega

end PvsNP.CutRank
