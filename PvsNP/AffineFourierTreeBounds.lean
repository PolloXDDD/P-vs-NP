import PvsNP.AffineFourierTreeCount

/-! Each node has the same Gaussian boundary parameter as a linear
cut, but the exterior is the entire complement of the subtree.
Two child dimensions bound the actual raw node convolution. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly)

def treeRank (n : Nat) (t : ClauseTree) (outside : FormCNF) : Nat :=
  cutRank n [] t.flatten outside

theorem tree_rank_bound {n : Nat} {t : ClauseTree} {outside : FormCNF}
    (ht : FormBounded n t.flatten) (ho : FormBounded n outside) :
    (t.contract n outside).length≤2^treeRank n t outside := by
  obtain ⟨p,ep,hp,eqp⟩ := prefix_exists (rs:=[]) (by intro r h; contradiction) ht
  obtain ⟨q,eq,hq,eqq⟩ := suffix_exists ho
  obtain ⟨b,eb,hb,_⟩ := boundary_exists hp hq
  have he : cutBoundary n [] t.flatten outside=some b := by simp [cutBoundary,ep,eq,eb]
  unfold treeRank cutRank
  rw [he]
  apply boundary_length hp hq eb (contract_fits ht outside) (contract_unique n t outside)
  intro v hv
  constructor
  · apply (implied_row_iff hp).mpr
    intro a len m
    have e := (eqp a len).mp m
    exact contract_compatible n t outside a len e v hv
  · have h := contract_kept n t outside v hv
    rw [eq] at h
    exact h

theorem tree_raw_bound {n : Nat} {l r : ClauseTree} {outside : FormCNF}
    (hl : FormBounded n l.flatten) (hr : FormBounded n r.flatten) (ho : FormBounded n outside) :
    (rawMul (l.contract n (outside++r.flatten)) (r.contract n (outside++l.flatten))).length≤
      2^(treeRank n l (outside++r.flatten)+treeRank n r (outside++l.flatten)) := by
  rw [raw_mul_length,Nat.pow_add]
  exact Nat.mul_le_mul (tree_rank_bound hl (bounded_cat ho hr)) (tree_rank_bound hr (bounded_cat ho hl))

theorem tree_merge_bound {n : Nat} {l r : ClauseTree} {outside : FormCNF}
    (hl : FormBounded n l.flatten) (hr : FormBounded n r.flatten) (ho : FormBounded n outside) :
    mergeChecks (rawMul (l.contract n (outside++r.flatten)) (r.contract n (outside++l.flatten)))≤
      (2^(treeRank n l (outside++r.flatten)+treeRank n r (outside++l.flatten)))^2 :=
  Nat.le_trans (merge_checks_bound _) (Nat.pow_le_pow_left (tree_raw_bound hl hr ho) 2)

theorem tree_mass_bound (n : Nat) (t : ClauseTree) (outside : FormCNF) :
    mass (t.contract n outside)≤2^(degree t.flatten+t.flatten.length) := by
  induction t generalizing outside with
  | empty =>
    apply Nat.le_trans (prune_mass _ _)
    simp [mass_constant,ClauseTree.flatten,degree]
  | leaf c =>
    apply Nat.le_trans (prune_mass _ _)
    exact clause_mass n c
  | node l r il ir =>
    apply Nat.le_trans (prune_mass _ _)
    apply Nat.le_trans (mul_mass _ _)
    have h := Nat.mul_le_mul (il (outside++r.flatten)) (ir (outside++l.flatten))
    rw [←Nat.pow_add] at h
    simp only [ClauseTree.flatten,degree_append,List.length_append]
    have e : degree l.flatten+l.flatten.length+(degree r.flatten+r.flatten.length)=
      degree l.flatten+degree r.flatten+(l.flatten.length+r.flatten.length) := by omega
    rwa [e] at h

structure NodeRecord where
  inside : FormCNF
  outside : FormCNF
  state : Poly
  rawProducts : Nat
  keyChecks : Nat
  deriving Repr

structure TreeMeasurement where
  state : Poly
  records : List NodeRecord
  deriving Repr

/-- The measured evaluator shares the child results. The raw count
and key-comparison count exclude the construction of leaf factors. -/
def measureTree (n : Nat) (outside : FormCNF) : ClauseTree → TreeMeasurement
  | .empty =>
    let p := (ClauseTree.empty).contract n outside
    ⟨p,[⟨[],outside,p,0,0⟩]⟩
  | .leaf c =>
    let p := (ClauseTree.leaf c).contract n outside
    ⟨p,[⟨[c],outside,p,0,0⟩]⟩
  | .node l r =>
    let a := measureTree n (outside++r.flatten) l
    let b := measureTree n (outside++l.flatten) r
    let raw := rawMul a.state b.state
    let p := prune (keep (suffixKernel n outside)) (BooleanPolynomial.normalize raw)
    ⟨p,⟨l.flatten++r.flatten,outside,p,raw.length,mergeChecks raw⟩::(a.records++b.records)⟩

theorem measured_state (n : Nat) (t : ClauseTree) (outside : FormCNF) :
    (measureTree n outside t).state=t.contract n outside := by
  induction t generalizing outside with
  | empty => rfl
  | leaf c => rfl
  | node l r il ir =>
    change prune (keep (suffixKernel n outside))
      (mul (measureTree n (outside++r.flatten) l).state (measureTree n (outside++l.flatten) r).state)=_
    rw [il,ir]
    rfl

theorem measured_records {n : Nat} {t : ClauseTree} {outside : FormCNF}
    (ht : FormBounded n t.flatten) (ho : FormBounded n outside) {x : NodeRecord}
    (hx : x∈(measureTree n outside t).records) :
    FormBounded n x.inside ∧ FormBounded n x.outside ∧
      x.state.length≤2^cutRank n [] x.inside x.outside := by
  induction t generalizing outside x with
  | empty =>
    have e : x=⟨[],outside,(ClauseTree.empty).contract n outside,0,0⟩ := by simpa [measureTree] using hx
    subst x
    exact ⟨ht,ho,tree_rank_bound ht ho⟩
  | leaf c =>
    have e : x=⟨[c],outside,(ClauseTree.leaf c).contract n outside,0,0⟩ := by simpa [measureTree] using hx
    subst x
    exact ⟨ht,ho,tree_rank_bound ht ho⟩
  | node l r il ir =>
    have hl := bounded_left ht
    have hr := bounded_right ht
    unfold measureTree at hx
    rcases List.mem_cons.mp hx with e | hm
    · subst x
      refine ⟨ht,ho,?_⟩
      change (measureTree n outside (.node l r)).state.length≤2^treeRank n (.node l r) outside
      rw [measured_state]
      exact tree_rank_bound ht ho
    · rcases List.mem_append.mp hm with hm | hm
      · exact il hl (bounded_cat ho hr) hm
      · exact ir hr (bounded_cat ho hl) hm

end PvsNP.CNF.Affine.Fourier
