import PvsNP.CutRank.Matching
import PvsNP.GridGrowth

/-!
The same syntactic order need not be shared across different formulas.
Each balanced partition of the square grid has a large triangular minor.
-/
set_option autoImplicit false

namespace PvsNP.CutRank
open CNF CNF.DecisionDiagram CNF.DecisionDiagram.Grid
open Lean.Grind

abbrev grid (n : Nat) := graphFormula (edges n)

structure Cut (n : Nat) (pre post : List Nat) : Prop where
  order : Order n (pre ++ post)
  bigLeft : n*n ≤ 4*pre.length
  bigRight : n*n ≤ 4*post.length

theorem Cut.disjoint {n : Nat} {pre post : List Nat} (h : Cut n pre post) :
    ∀ i ∈ post, i ∉ pre :=
  fun i hi hj => (List.nodup_append.mp h.order.1).2.2 i hj i hi rfl

theorem midpoint {n : Nat} {xs : List Nat} (hn : 2 ≤ n) (valid : Order n xs) :
    Cut n (xs.take (n*n/2)) (xs.drop (n*n/2)) := by
  have len := order_length valid
  have square : 4 ≤ n*n := Nat.mul_le_mul hn hn
  constructor
  · rwa [List.take_append_drop]
  · rw [List.length_take,len,Nat.min_eq_left (Nat.div_le_self ..)]
    omega
  · rw [List.length_drop,len]
    omega

/-- A common geometric witness for several representation bounds. -/
theorem matching_at_cut {n : Nat} {pre post : List Nat}
    (pos : 0 < n) (h : Cut n pre post) :
    ∃ ms, n ≤ 8*ms.length ∧ (lefts ms).Nodup ∧ (rights ms).Nodup ∧
      Across pre post ms ∧ Induced (edges n) ms := by
  have bal := balanced_of_parts h.order h.bigLeft h.bigRight
  obtain ⟨v,hv⟩ := balanced_mixed_axis pos bal
  let color := fun i => pre.contains i
  obtain ⟨p,hp⟩ := large_parity (mixedLines n (colorAt n color v))
  have indep := selected_independent n color v p
  have cover : ∀ i < n*n, i ∈ pre ∨ i ∈ post :=
    fun i hi => List.mem_append.mp ((h.order.2 i).mpr hi)
  refine ⟨selected n color v p,?_,independent_lefts indep,independent_rights indep,
    selected_across cover,
    independent_induced indep (fun _ he => (selected_edges he).1) (loopless n)⟩
  rw [selected,List.length_map]
  unfold color at *
  omega

variable {R : Type} [CommRing R]

theorem grid_balanced (domain : NoZeroProducts R) {n : Nat} {pre post : List Nat}
    (pos : 0 < n) (h : Cut n pre post) (ts : List (Term Bits Bits R))
    (correct : Supports ts (grid n) pre post) :
    2^((n+7)/8) ≤ ts.length := by
  obtain ⟨ms,size,ln,rn,ac,ind⟩ := matching_at_cut pos h
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show (n+7)/8 ≤ ms.length by omega))
    (induced_matching domain ts ln rn ac h.disjoint ind correct)

theorem grid_all_orders (domain : NoZeroProducts R) {n : Nat} {xs : List Nat}
    (hn : 2 ≤ n) (valid : Order n xs) (ts : List (Term Bits Bits R))
    (correct : Supports ts (grid n) (xs.take (n*n/2)) (xs.drop (n*n/2))) :
    2^((n+7)/8) ≤ ts.length :=
  grid_balanced domain (by omega) (midpoint hn valid) ts correct

/-- The side length is chosen before the coefficient ring, the cut
    and the decomposition. It can also exceed an arbitrary threshold. -/
theorem grid_growth (coef degree threshold : Nat) :
    ∃ n, threshold ≤ n ∧ 2 ≤ n ∧
      coef * ((formulaCode (grid n)).length + 1)^degree < 2^((n+7)/8) := by
  obtain ⟨t,ht⟩ := exp_beats_affine (4*degree) (coef+17*degree+threshold)
  let n := 8*2^t
  have one : 1 ≤ 2^t := Nat.one_le_pow _ _ (by decide)
  refine ⟨n,by omega,by omega,?_⟩
  have cap := Nat.mul_le_mul (show coef ≤ 2^coef from Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (code_power t) degree)
  rw [←Nat.pow_mul,←Nat.pow_add] at cap
  apply Nat.lt_of_le_of_lt cap
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm t degree,←Nat.mul_assoc]
  omega

theorem no_poly_support (coef degree threshold : Nat) :
    ∃ n, threshold ≤ n ∧ 2 ≤ n ∧
      ∀ (K : Type) [CommRing K], NoZeroProducts K →
        ∀ pre post, Cut n pre post → ∀ ts : List (Term Bits Bits K),
          Supports ts (grid n) pre post →
            coef * ((formulaCode (grid n)).length + 1)^degree < ts.length := by
  obtain ⟨n,large,hn,lt⟩ := grid_growth coef degree threshold
  refine ⟨n,large,hn,?_⟩
  intro K _ dom pre post h ts correct
  exact Nat.lt_of_lt_of_le lt (grid_balanced dom (by omega) h ts correct)

end PvsNP.CutRank
