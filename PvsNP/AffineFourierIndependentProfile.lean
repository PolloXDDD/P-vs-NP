import PvsNP.AffineFourierIndependentSolve

/-! Inspect the actual independent decomposition before any
counting. Each leaf rank is the exact observable dimension of one
remaining quotient problem. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def observableRank (n : Nat) (f : FormCNF) : Nat :=
  match buildPlan n (homogeneous f) with
  | none => n
  | some p => pivotCount p

theorem observable_rank_identity {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    observableRank n f+nullity n (suffixKernel n f)=n := by
  obtain ⟨p,ep⟩ := quotient_plan_exists hf
  have e : suffixKernel n f=some ⟨signature p,p.basis⟩ := by
    simp [suffixKernel,normalizeSpace,ep]
  have width := (plan_sound (homogeneous_bounded hf) ep).1
  simp only [observableRank,ep,nullity,e,signature]
  exact (pivot_free_width p).trans width

theorem cut_observable_identity {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) :
    cutRank n [] f g+observableRank n (f++g)=observableRank n f+observableRank n g := by
  -- The reverse inequality is the exact dimension identity, not
  -- a consequence of truncated subtraction alone.
  obtain ⟨p,ep,hp,eqp⟩ := suffix_exists hf
  obtain ⟨q,eq,hq,eqq⟩ := suffix_exists hg
  obtain ⟨b,eb,hb,eqb⟩ := boundary_exists hp hq
  obtain ⟨t,et,ht,eqt⟩ := suffix_exists (bounded_cat hf hg)
  have zp := (eqp _ (by simp)).mpr (prefix_zero n [] f)
  have zq := (eqq _ (by simp)).mpr (prefix_zero n [] g)
  have joint : Equiv n t.basis (p.basis++q.basis) := by
    intro a len
    rw [eqt a len,homogeneous_append,model_append,model_append,eqp a len,eqq a len]
  have dim := boundary_dimension_identity hp hq hb ht zp zq eqb joint
  have same : prefixKernel n [] f=suffixKernel n f := rfl
  have br : cutRank n [] f g=b.key.free := by simp [cutRank,cutBoundary,same,ep,eq,eb]
  have rf := observable_rank_identity hf
  have rg := observable_rank_identity hg
  have rt := observable_rank_identity (bounded_cat hf hg)
  simp only [ep,eq,et,nullity] at rf rg rt
  omega

theorem independent_rank_add {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (rank : cutRank n [] f g=0) :
    observableRank n (f++g)=observableRank n f+observableRank n g := by
  have e := cut_observable_identity hf hg
  rw [rank,Nat.zero_add] at e
  exact e

theorem independent_rank_iff {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) :
    cutRank n [] f g=0 ↔ observableRank n (f++g)=observableRank n f+observableRank n g := by
  have e := cut_observable_identity hf hg
  omega

/-- Lists the ranks of exactly those subproblems on which the
independent tree solver invokes the quotient solver. -/
def independentRanks (n : Nat) : ClauseTree → List Nat
  | .empty => [observableRank n []]
  | .leaf c => [observableRank n [c]]
  | .node l r =>
    if primalCutRank n [] l.flatten r.flatten=0 then
      independentRanks n l++independentRanks n r
    else [observableRank n (l.flatten++r.flatten)]

theorem independent_ranks_sum {n : Nat} {t : ClauseTree} (hf : FormBounded n t.flatten) :
    (independentRanks n t).sum=observableRank n t.flatten := by
  induction t with
  | empty => simp [independentRanks,ClauseTree.flatten]
  | leaf c => simp [independentRanks,ClauseTree.flatten]
  | node l r il ir =>
    have hl := bounded_left hf
    have hr := bounded_right hf
    simp only [independentRanks,ClauseTree.flatten]
    split
    next rank =>
      rw [primal_cut_rank (rs:=[]) (by intro r h; contradiction) hl hr] at rank
      rw [List.sum_append,il hl,ir hr,independent_rank_add hl hr rank]
    next _ => simp

theorem independent_ranks_le {n : Nat} {t : ClauseTree} (hf : FormBounded n t.flatten) :
    (independentRanks n t).sum≤n := by
  rw [independent_ranks_sum hf]
  have h := observable_rank_identity hf
  omega

theorem observable_rank_perm {n : Nat} {f g : FormCNF} (hf : FormBounded n f)
    (e : f.Perm g) : observableRank n f=observableRank n g := by
  have h := kernel_nullity_perm hf e
  have ef := observable_rank_identity hf
  have eg := observable_rank_identity (perm_bounded hf e)
  omega

theorem independent_solve_perm {n : Nat} {f : FormCNF} {t : ClauseTree}
    (hf : FormBounded n f) (e : f.Perm t.flatten) (triple : Bool) :
    (independentTreeSolve triple n t).Correct n [] f := by
  have ht := perm_bounded hf e
  obtain ⟨hc,hw,hn⟩ := independent_tree_correct ht triple
  have cnt : countForms n [] t.flatten=countForms n [] f := by
    rw [count_forms_exact (by intro r h; contradiction) ht,count_forms_exact (by intro r h; contradiction) hf]
    apply congrArg List.length
    apply List.filter_congr
    intro a ha
    rw [test_perm e a]
  refine ⟨hc.trans cnt,?_,hn⟩
  intro w h
  obtain ⟨len,rs,yes⟩ := hw w h
  exact ⟨len,rs,by rwa [test_perm e w]⟩

def orderedIndependentSolve (triple : Bool) (n : Nat) (f : FormCNF) : Solved :=
  independentTreeSolve triple n (balancedTree f)

theorem ordered_independent_correct {n : Nat} {f : FormCNF} (hf : FormBounded n f) (triple : Bool) :
    (orderedIndependentSolve triple n f).Correct n [] f := by
  apply independent_solve_perm hf _ triple
  rw [balanced_tree_exact]

def greedyIndependentSolve (triple : Bool) (n : Nat) (f : FormCNF) : Solved :=
  independentTreeSolve triple n (primalGreedyTree n f)

theorem greedy_independent_correct {n : Nat} {f : FormCNF} (hf : FormBounded n f) (triple : Bool) :
    (greedyIndependentSolve triple n f).Correct n [] f := by
  apply independent_solve_perm hf _ triple
  rw [primal_greedy_tree_exact hf,fast_greedy_tree_exact]
  exact greedy_tree_perm n f

end PvsNP.CNF.Affine.Fourier
