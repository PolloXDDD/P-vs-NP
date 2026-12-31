import PvsNP.AffineFourierDenseCuts

/-! Ordinary CNFs admit exact rank scoring with occurrence flags
alone. This removes all Gaussian normalizations from tree selection
for the coordinate subclass; contraction still uses its own kernels. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def coordinateScore (n : Nat) (z : ClauseTree × List ClauseTree) : Nat :=
  (sharedFlags (flags n z.1.flatten) (flags n (forestFlatten z.2))).count true

theorem coordinate_sub {n : Nat} {f g : FormCNF}
    (h : CoordinateFormula n f) (sub : g⊆f) : CoordinateFormula n g := by
  intro r hr
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
  exact h r (List.mem_flatMap.mpr ⟨c,sub hc,hm⟩)

theorem coordinate_score_eq {n : Nat} {xs : List ClauseTree}
    (h : CoordinateFormula n (forestFlatten xs)) {z : ClauseTree × List ClauseTree}
    (hm : z∈pairChoices xs) : coordinateScore n z=score n z := by
  obtain ⟨p,rest⟩ := z
  have e := (pair_choice_info hm).1
  change (forestFlatten xs).Perm (p.flatten++forestFlatten rest) at e
  exact (coordinate_cut_rank
    (coordinate_sub h (fun _ hc => e.mem_iff.mpr (List.mem_append_left _ hc)))
    (coordinate_sub h (fun _ hc => e.mem_iff.mpr (List.mem_append_right _ hc)))).symm

def coordinateBest (n : Nat) : List (ClauseTree × List ClauseTree) →
    Option ((ClauseTree × List ClauseTree) × Nat)
  | [] => none
  | z::zs =>
    let rank := coordinateScore n z
    match coordinateBest n zs with
    | none => some (z,rank)
    | some (w,r) => if rank≤r then some (z,rank) else some (w,r)

theorem coordinate_best_eq (n : Nat) (zs : List (ClauseTree × List ClauseTree))
    (h : ∀ z∈zs,coordinateScore n z=score n z) :
    coordinateBest n zs=scoredBest n zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    unfold coordinateBest scoredBest
    rw [h z (by simp),ih (fun w hw => h w (by simp [hw]))]
    rfl

def coordinateGreedyForest (n : Nat) : Nat → List ClauseTree → ClauseTree
  | 0,xs => forestTree xs
  | _+1,[] => .empty
  | _+1,[t] => t
  | fuel+1,l::r::ts =>
    match coordinateBest n (pairChoices (l::r::ts)) with
    | none => forestTree (l::r::ts)
    | some ((p,rest),_) => coordinateGreedyForest n fuel (p::rest)

theorem coordinate_greedy_exact {n : Nat} (fuel : Nat) (xs : List ClauseTree)
    (h : CoordinateFormula n (forestFlatten xs)) :
    coordinateGreedyForest n fuel xs=fastGreedyForest n fuel xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons l xs =>
      cases xs with
      | nil => rfl
      | cons r ts =>
        unfold coordinateGreedyForest fastGreedyForest
        rw [coordinate_best_eq _ _ (fun _ hz => coordinate_score_eq h hz),scored_exact]
        cases e : bestChoice n (pairChoices (l::r::ts)) with
        | none => rfl
        | some z =>
          obtain ⟨p,rest⟩ := z
          exact ih _ (coordinate_sub h (fun _ hc => ((pair_choice_info (best_mem e)).1.mem_iff).mpr hc))

def coordinateGreedyTree (n : Nat) (f : FormCNF) : ClauseTree :=
  coordinateGreedyForest n f.length (f.map ClauseTree.leaf)

theorem coordinate_greedy_tree_exact {n : Nat} {f : FormCNF} (h : CoordinateFormula n f) :
    coordinateGreedyTree n f=fastGreedyTree n f := by
  unfold coordinateGreedyTree fastGreedyTree
  exact coordinate_greedy_exact _ _ (by rwa [leaf_forest])

theorem coordinate_greedy_count {n : Nat} {f : FormCNF} (h : CoordinateFormula n f) :
    treeCount n (coordinateGreedyTree n f)=Int.ofNat (countForms n [] f) := by
  rw [coordinate_greedy_tree_exact h]
  exact fast_greedy_count (coordinate_formula_bounded h)

end PvsNP.CNF.Affine.Fourier
