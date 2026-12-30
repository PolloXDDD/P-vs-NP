import PvsNP.Sparse.Support

/-!
A mark can choose its own Rice parameter. Paying the parameter in
unary keeps the packet self-delimiting, so a bound proved with any
schedule of parameters still refers to one fixed packet scheme.
-/
set_option autoImplicit false
namespace PvsNP.Sparse
open Cumulative TimeSpace Trimmed
variable {q R : Nat}

def candidate (h : Nat) (u : Mark q R) : Bits :=
  header h ++ field (q.log2+1) u.1.val ++ pack h (runs 0 (tape u))

theorem candidate_prefix {h j : Nat} {u v : Mark q R} {x y : Bits}
    (eq : candidate h u ++ x = candidate j v ++ y) : u = v ∧ x = y := by
  simp only [candidate,List.append_assoc] at eq
  obtain ⟨rfl,e⟩ := header_prefix eq
  obtain ⟨state,e'⟩ := field_prefix (Nat.lt_trans u.1.isLt Nat.lt_log2_self)
    (Nat.lt_trans v.1.isLt Nat.lt_log2_self) e
  obtain ⟨same,tail⟩ := pack_prefix e'
  exact ⟨tape_inj (Fin.ext state) same,tail⟩

theorem shortest_exists (u : Mark q R) :
    ∃ j, ∀ h, (candidate j u).length ≤ (candidate h u).length := by
  obtain ⟨_,⟨j,rfl⟩,low⟩ := least_exists (fun n => ∃ h, (candidate h u).length = n)
    (candidate 0 u).length ⟨0,rfl⟩
  exact ⟨j,fun h => low _ ⟨h,rfl⟩⟩

noncomputable def shortest (u : Mark q R) :=
  candidate (Classical.choose (shortest_exists u)) u

theorem shortest_pos (u : Mark q R) : 0 < (shortest u).length := by
  simp [shortest,candidate,header]
  omega

theorem shortest_unique {xs ys : List (Mark q R)}
    (eq : xs.flatMap shortest = ys.flatMap shortest) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have e := congrArg List.length eq
      have := shortest_pos y
      rw [List.flatMap_nil,List.flatMap_cons,List.length_append,List.length_nil] at e
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have e := congrArg List.length eq
      have := shortest_pos x
      rw [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil] at e
      omega
    | cons y ys =>
      rw [List.flatMap_cons,List.flatMap_cons] at eq
      obtain ⟨rfl,tail⟩ := candidate_prefix eq
      exact congrArg (List.cons _) (ih tail)

noncomputable def sparse : Scheme := ⟨shortest,shortest_unique⟩

def price (q h r s : Nat) := q.log2 + 3 + h + (h+3)*s + (2*r+1)/2^h

theorem price_mono {q h r r' s s' : Nat} (hr : r ≤ r') (hs : s ≤ s') :
    price q h r s ≤ price q h r' s' := by
  unfold price
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _)
    (Nat.div_le_div_right (by omega))

theorem shortest_bound {c : Config q} {r s : Nat} (small : Stored r c)
    (few : Few s c) (h R : Nat) :
    (shortest (mark R c)).length ≤ price q h r s := by
  apply Nat.le_trans (Classical.choose_spec (shortest_exists (mark R c)) h)
  have b := tape_cost small few h R
  simp only [candidate,List.length_append,header,List.length_replicate,List.length_cons,
    List.length_nil,field_length,price]
  omega

/-- s bounds the number of nonblank cells at each live time. -/
def Occupancy (m : Machine) (x : Bits) (t : Nat) (s : Nat → Nat) : Prop :=
  ∀ i, i ≤ t → ∀ c, atTime m x i = .live c → Few (s i) c

def weights (q : Nat) (h r s : Nat → Nat) (i : Nat) := price q (h i) (r i) (s i)

theorem sparse_cost {m : Machine} {x : Bits} {t : Nat} {r s : Nat → Nat}
    (rad : During m x t r) (occ : Occupancy m x t s) (h : Nat → Nat) (R : Nat) :
    Covers sparse m x R t {state := m.start} (weights m.q h r s) := by
  intro i hi c live
  exact shortest_bound (rad i hi c live) (occ i hi c live) _ _

end PvsNP.Sparse
