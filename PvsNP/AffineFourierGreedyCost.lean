import PvsNP.AffineFourierTreeWork

/-! Rank search is not free: a forest of m components enumerates
m(m-1) ordered pairs. The greedy selector's charge counts rank
comparisons, separately from contraction and Gaussian algebra. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem flat_map_length_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x∈xs,(f x).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (f x++xs.flatMap f).length=_
    rw [List.length_append,h x (by simp),ih (fun y hy => h y (by simp [hy])),
      List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem pair_choices_length (xs : List ClauseTree) :
    (pairChoices xs).length=xs.length*(xs.length-1) := by
  unfold pairChoices
  rw [flat_map_length_const _ _ (xs.length-1),choices_length]
  intro z hz
  obtain ⟨l,rest⟩ := z
  rw [List.length_map,choices_length]
  have q := choice_length hz
  omega

def greedyTrials (n : Nat) : Nat → List ClauseTree → Nat
  | 0,_ => 0
  | _+1,[] => 0
  | _+1,[_] => 0
  | fuel+1,l::r::ts =>
    let pairs := pairChoices (l::r::ts)
    pairs.length+match bestChoice n pairs with
      | none => 0
      | some (p,rest) => greedyTrials n fuel (p::rest)

theorem greedy_trials_bound (n fuel : Nat) (xs : List ClauseTree) :
    greedyTrials n fuel xs≤fuel*xs.length^2 := by
  induction fuel generalizing xs with
  | zero => simp [greedyTrials]
  | succ fuel ih =>
    cases xs with
    | nil => simp [greedyTrials]
    | cons l xs =>
      cases xs with
      | nil => simp [greedyTrials]
      | cons r ts =>
        let xs := l::r::ts
        have b : (pairChoices xs).length≤xs.length^2 := by
          rw [pair_choices_length,Nat.pow_succ,Nat.pow_one]
          exact Nat.mul_le_mul_left _ (by omega)
        change (pairChoices xs).length+(match bestChoice n (pairChoices xs) with
          | none => 0
          | some (p,rest) => greedyTrials n fuel (p::rest))≤(fuel+1)*xs.length^2
        cases e : bestChoice n (pairChoices xs) with
        | none =>
          change (pairChoices xs).length+0≤(fuel+1)*xs.length^2
          rw [Nat.add_mul,Nat.one_mul]
          omega
        | some z =>
          obtain ⟨p,rest⟩ := z
          have len := (pair_choice_info (best_mem e)).2
          have le := Nat.mul_le_mul_left fuel (Nat.pow_le_pow_left
            (show (p::rest).length≤xs.length by simp; omega) 2)
          have q := Nat.le_trans (ih _) le
          change (pairChoices xs).length+greedyTrials n fuel (p::rest)≤(fuel+1)*xs.length^2
          rw [Nat.add_mul,Nat.one_mul]
          omega


/-- Compute each candidate score once and retain the winning score
beside the indexed pair. -/
def scoredBest (n : Nat) : List (ClauseTree × List ClauseTree) →
    Option ((ClauseTree × List ClauseTree) × Nat)
  | [] => none
  | z::zs =>
    let rank := score n z
    match scoredBest n zs with
    | none => some (z,rank)
    | some (w,r) => if rank≤r then some (z,rank) else some (w,r)

theorem scored_exact (n : Nat) (xs : List (ClauseTree × List ClauseTree)) :
    scoredBest n xs=(bestChoice n xs).map (fun z => (z,score n z)) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    unfold scoredBest bestChoice
    rw [ih]
    cases e : bestChoice n zs with
    | none => rfl
    | some w =>
      change (if score n z≤score n w then some (z,score n z) else some (w,score n w))=
        (if score n z≤score n w then some z else some w).map (fun t => (t,score n t))
      split <;> rfl

def fastGreedyForest (n : Nat) : Nat → List ClauseTree → ClauseTree
  | 0,xs => forestTree xs
  | _+1,[] => .empty
  | _+1,[t] => t
  | fuel+1,l::r::ts =>
    match scoredBest n (pairChoices (l::r::ts)) with
    | none => forestTree (l::r::ts)
    | some ((p,rest),_) => fastGreedyForest n fuel (p::rest)

theorem fast_greedy_exact (n fuel : Nat) (xs : List ClauseTree) :
    fastGreedyForest n fuel xs=greedyForest n fuel xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons l xs =>
      cases xs with
      | nil => rfl
      | cons r ts =>
        unfold fastGreedyForest greedyForest
        rw [scored_exact]
        cases e : bestChoice n (pairChoices (l::r::ts)) with
        | none => rfl
        | some z =>
          obtain ⟨p,rest⟩ := z
          exact ih _

def fastGreedyTree (n : Nat) (f : FormCNF) : ClauseTree :=
  fastGreedyForest n f.length (f.map ClauseTree.leaf)

theorem fast_greedy_tree_exact (n : Nat) (f : FormCNF) :
    fastGreedyTree n f=greedyTree n f := fast_greedy_exact n _ _

theorem fast_greedy_count {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    treeCount n (fastGreedyTree n f)=Int.ofNat (countForms n [] f) := by
  rw [fast_greedy_tree_exact]
  exact greedy_count_exact hf

end PvsNP.CNF.Affine.Fourier
