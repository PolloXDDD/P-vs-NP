import PvsNP.CutRank.Elimination
import PvsNP.InducedMatching

/-!
On an induced matching Dot's paired assignments give more than
distinct residual functions. Their mixed evaluations form a triangular
minor. This forces exponentially many separated terms even with
cancellation and arbitrary nonzero weights on accepted inputs.
-/
set_option autoImplicit false

namespace PvsNP.CutRank
open CNF CNF.DecisionDiagram
open CNF.ParityProjection (words words_length word_length)
open Lean.Grind

def Includes : Bits → Bits → Prop
  | [], [] => True
  | u::us, v::vs => (v = true → u = true) ∧ Includes us vs
  | _, _ => False

theorem map_includes (is : List Nat) (a b : Nat → Bool)
    (h : ∀ i ∈ is, b i = true → a i = true) :
    Includes (is.map a) (is.map b) := by
  induction is with
  | nil => exact True.intro
  | cons i is ih =>
    exact ⟨h i (List.mem_cons_self ..),ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))⟩

/-- A word occurring earlier in this order cannot contain every
    true coordinate of a later word. -/
theorem words_triangular (n : Nat) :
    (words n).Pairwise (fun u v => ¬ Includes u v) := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨ih.imp (fun h inc => h inc.2),ih.imp (fun h inc => h inc.2),?_⟩
    intro u hu v hv inc
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact Bool.false_ne_true (inc.1 rfl)

theorem mixed_includes {es ms : List Edge} {pre post : List Nat} {u v : Bits}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (lu : u.length = ms.length) (lv : v.length = ms.length)
    (ac : Across pre post ms) (disj : ∀ i ∈ post, i ∉ pre)
    (ind : Induced es ms)
    (sat : Residual.satisfies (mixed pre (graphAssignment ms u) (graphAssignment ms v))
      (graphFormula es)) :
    Includes u v := by
  have inc := map_includes (lefts ms) (InterfaceTable.decode (lefts ms) u)
    (InterfaceTable.decode (lefts ms) v) (by
      intro i hi
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
      exact mixed_pair_implication ln rn lu lv ac disj ind he sat)
  have ul : u.length = (lefts ms).length := by simpa [lefts] using lu
  have vl : v.length = (lefts ms).length := by simpa [lefts] using lv
  rwa [encode_decode ln ul,encode_decode ln vl] at inc

variable {R : Type} [CommRing R]

/-- Each factor can be an arbitrary function of its entire side.
    Only vanishing on exactly the rejecting assignments is required. -/
def Supports (ts : List (Term Bits Bits R)) (f : Formula) (pre post : List Nat) : Prop :=
  ∀ a : Nat → Bool, value ts (pre.map a) (post.map a) ≠ 0 ↔ Residual.satisfies a f

theorem induced_matching (domain : NoZeroProducts R)
    (ts : List (Term Bits Bits R)) {es ms : List Edge} {pre post : List Nat}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (ac : Across pre post ms) (disj : ∀ i ∈ post, i ∉ pre)
    (ind : Induced es ms) (correct : Supports ts (graphFormula es) pre post) :
    2^ms.length ≤ ts.length := by
  rw [← words_length]
  apply triangular domain _ (fun u => pre.map (graphAssignment ms u))
    (fun v => post.map (graphAssignment ms v))
  · intro u hu
    exact (correct _).mpr (graph_assignment_sat ln rn (word_length hu)
      (fun _ h => across_disjoint ac disj h) ind)
  · refine List.Pairwise.imp_of_mem ?_ (words_triangular ms.length)
    intro u v hu hv no
    apply Classical.byContradiction
    intro nz
    apply no
    apply mixed_includes ln rn (word_length hu) (word_length hv) ac disj ind
    apply (correct _).mp
    rw [mixed_pre,mixed_post disj]
    exact nz

end PvsNP.CutRank
