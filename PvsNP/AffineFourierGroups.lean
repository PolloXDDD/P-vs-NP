import PvsNP.AffineFourierTreeOrder

/-! Cheap structural grouping before any rank search. Equal clauses
can be made siblings even if their occurrences are far apart in the
input. The group builder retains all occurrences and their scaling. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem partition_perm {α : Type} (p : α → Bool) (xs : List α) :
    xs.Perm (xs.filter p++xs.filter (fun x => !p x)) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons a as ih =>
    cases e : p a
    · simp only [List.filter_cons,e,Bool.not_false,ite_true]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons,e,ite_true,Bool.not_true,List.cons_append]
      exact ih.cons a

def groupForest : Nat → FormCNF → List ClauseTree
  | 0,f => f.map ClauseTree.leaf
  | _+1,[] => []
  | k+1,c::f =>
    let same := f.filter (fun d => d==c)
    let rest := f.filter (fun d => !(d==c))
    balancedTree (c::same)::groupForest k rest

theorem group_forest_perm (fuel : Nat) (f : FormCNF) :
    f.Perm (forestFlatten (groupForest fuel f)) := by
  induction fuel generalizing f with
  | zero => rw [groupForest,leaf_forest]
  | succ k ih =>
    cases f with
    | nil => exact List.Perm.nil
    | cons c f =>
      let same := f.filter (fun d => d==c)
      let rest := f.filter (fun d => !(d==c))
      change (c::f).Perm ((balancedTree (c::same)).flatten++forestFlatten (groupForest k rest))
      rw [balanced_tree_exact,List.cons_append]
      exact ((partition_perm (fun d => d==c) f).cons c).trans
        ((ih rest).append_left (c::same))

def groupedTree (f : FormCNF) : ClauseTree :=
  let xs := groupForest f.length f
  balancedForest xs.length xs

theorem grouped_tree_perm (f : FormCNF) : f.Perm (groupedTree f).flatten := by
  unfold groupedTree
  rw [balanced_flatten]
  exact group_forest_perm f.length f

theorem grouped_count_exact {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    treeCount n (groupedTree f)=Int.ofNat (countForms n [] f) :=
  tree_count_perm hf (grouped_tree_perm f)

/-- Grouped initial trees can also be passed to the verified rank-aware
greedy builder. This avoids making the greedy search rediscover all
identical factors at high cost. -/
def groupedGreedy (n : Nat) (f : FormCNF) : ClauseTree :=
  let xs := groupForest f.length f
  greedyForest n xs.length xs

theorem grouped_greedy_perm (n : Nat) (f : FormCNF) :
    f.Perm (groupedGreedy n f).flatten :=
  (group_forest_perm f.length f).trans (greedy_perm n _ _)

theorem grouped_greedy_exact {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    treeCount n (groupedGreedy n f)=Int.ofNat (countForms n [] f) :=
  tree_count_perm hf (grouped_greedy_perm n f)

end PvsNP.CNF.Affine.Fourier
