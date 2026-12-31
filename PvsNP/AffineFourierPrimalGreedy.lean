import PvsNP.AffineFourierRankIdentity

/-! Cache the global nullity once, and score each candidate using
only its two primal systems. This preserves the exact greedy choice
including tie breaking, not just the final satisfiability result. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem perm_bounded {n : Nat} {f g : FormCNF} (hf : FormBounded n f) (e : f.Perm g) :
    FormBounded n g := fun c hc l hl => hf c (e.mem_iff.mpr hc) l hl

theorem kernel_nullity_perm {n : Nat} {f g : FormCNF} (hf : FormBounded n f) (e : f.Perm g) :
    nullity n (suffixKernel n f)=nullity n (suffixKernel n g) := by
  obtain ⟨p,ep,hp,eqp⟩ := suffix_exists hf
  obtain ⟨q,eq,hq,eqq⟩ := suffix_exists (perm_bounded hf e)
  have joint : Equiv n p.basis q.basis := by
    intro a len
    rw [eqp a len,eqq a len]
    have h := (e.map (fun c => c.map fun l => (l.1.1,false))).flatten
    change Model ((f.map _).flatten) a ↔ Model ((g.map _).flatten) a
    exact ⟨fun m r hr => m r (h.mem_iff.mpr hr),fun m r hr => m r (h.mem_iff.mp hr)⟩
  have key := (canonical_iff hp.1 hq.1).mpr joint
  rw [hp.2,hq.2] at key
  simp only [Option.some.injEq] at key
  simp [ep,eq,nullity,key]

def primalScore (n globalFree : Nat) (z : ClauseTree × List ClauseTree) : Nat :=
  n+globalFree-(nullity n (suffixKernel n z.1.flatten)+
    nullity n (suffixKernel n (forestFlatten z.2)))

theorem primal_score_eq {n : Nat} {xs : List ClauseTree}
    (h : FormBounded n (forestFlatten xs)) {z : ClauseTree × List ClauseTree}
    (hm : z∈pairChoices xs) :
    primalScore n (nullity n (suffixKernel n (forestFlatten xs))) z=score n z := by
  obtain ⟨t,rest⟩ := z
  have e := (pair_choice_info hm).1
  change (forestFlatten xs).Perm (t.flatten++forestFlatten rest) at e
  have hb := perm_bounded h e
  have hl : FormBounded n t.flatten := fun c hc l hl => hb c (List.mem_append_left _ hc) l hl
  have hr : FormBounded n (forestFlatten rest) := fun c hc l hl => hb c (List.mem_append_right _ hc) l hl
  rw [primalScore,kernel_nullity_perm h e]
  exact primal_cut_rank (rs:=[]) (by intro r hr; contradiction) hl hr

def primalBest (n globalFree : Nat) : List (ClauseTree × List ClauseTree) →
    Option ((ClauseTree × List ClauseTree) × Nat)
  | [] => none
  | z::zs =>
    let rank := primalScore n globalFree z
    match primalBest n globalFree zs with
    | none => some (z,rank)
    | some (w,r) => if rank≤r then some (z,rank) else some (w,r)

theorem primal_best_eq (n g : Nat) (zs : List (ClauseTree × List ClauseTree))
    (h : ∀ z∈zs,primalScore n g z=score n z) :
    primalBest n g zs=scoredBest n zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    unfold primalBest scoredBest
    rw [h z (by simp),ih (fun w hw => h w (by simp [hw]))]
    rfl

def primalGreedyForest (n globalFree : Nat) : Nat → List ClauseTree → ClauseTree
  | 0,xs => forestTree xs
  | _+1,[] => .empty
  | _+1,[t] => t
  | fuel+1,l::r::ts =>
    match primalBest n globalFree (pairChoices (l::r::ts)) with
    | none => forestTree (l::r::ts)
    | some ((p,rest),_) => primalGreedyForest n globalFree fuel (p::rest)

theorem primal_greedy_exact {n : Nat} (fuel : Nat) (xs : List ClauseTree)
    (h : FormBounded n (forestFlatten xs)) :
    primalGreedyForest n (nullity n (suffixKernel n (forestFlatten xs))) fuel xs=
      fastGreedyForest n fuel xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons l xs =>
      cases xs with
      | nil => rfl
      | cons r ts =>
        unfold primalGreedyForest fastGreedyForest
        rw [primal_best_eq _ _ _ (fun _ hz => primal_score_eq h hz),scored_exact]
        cases e : bestChoice n (pairChoices (l::r::ts)) with
        | none => rfl
        | some z =>
          obtain ⟨p,rest⟩ := z
          have perm := (pair_choice_info (best_mem e)).1
          have eq := kernel_nullity_perm h perm
          simp only [Option.map_some]
          rw [eq]
          exact ih _ (perm_bounded h perm)

def primalGreedyTree (n : Nat) (f : FormCNF) : ClauseTree :=
  primalGreedyForest n (nullity n (suffixKernel n f)) f.length (f.map ClauseTree.leaf)

theorem primal_greedy_tree_exact {n : Nat} {f : FormCNF} (h : FormBounded n f) :
    primalGreedyTree n f=fastGreedyTree n f := by
  unfold primalGreedyTree fastGreedyTree
  have q := primal_greedy_exact f.length (f.map ClauseTree.leaf) (by rw [leaf_forest]; exact h)
  rw [leaf_forest] at q
  exact q

theorem primal_greedy_count {n : Nat} {f : FormCNF} (h : FormBounded n f) :
    treeCount n (primalGreedyTree n f)=Int.ofNat (countForms n [] f) := by
  rw [primal_greedy_tree_exact h]
  exact fast_greedy_count h

end PvsNP.CNF.Affine.Fourier
