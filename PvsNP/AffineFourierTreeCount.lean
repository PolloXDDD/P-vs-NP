import PvsNP.AffineFourierTree

/-! Exact model counts for every binary contraction tree and every
permutation of its clauses. The contextual theorem also recovers
each retained coefficient, not just the final scalar. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient constant)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)

theorem degree_append (f g : FormCNF) : degree (f++g)=degree f+degree g := by
  simp [degree,List.map_append,List.sum_append]

theorem test_forms_append (f g : FormCNF) (a : Bits) :
    testForms (f++g) a=(testForms f a && testForms g a) := by simp [testForms,List.all_append]

theorem full_eval (n : Nat) (t : ClauseTree) (a : Bits) :
    eval a (t.full n)=eval a (formulaProduct n t.flatten) := by
  induction t with
  | empty => rfl
  | leaf c =>
    change eval a (clauseNumerator n c)=eval a (mul (clauseNumerator n c) (constant n 1))
    rw [eval_mul,eval_constant,Int.mul_one]
  | node l r il ir =>
    rw [ClauseTree.full,eval_mul,il,ir]
    simp only [ClauseTree.flatten,formula_product_eval,degree_append,test_forms_append,Int.pow_add,indicator_and]
    ac_rfl

theorem zero_pair_single {n : Nat} {p : Poly} {s : Bits}
    (hp : BooleanPolynomial.Fits n p) (hs : s.length=n) :
    zeroPair n p [(s,1)]=coefficient s p := by
  have hq : BooleanPolynomial.Fits n [(s,1)] := by
    intro t ht
    have e : t=(s,1) := by simpa using ht
    subst t
    exact hs
  have eq : zeroPair n p [(s,1)]=zeroPair n [(s,1)] p := by
    unfold zeroPair
    apply coefficient_ext (by simp) (fits_mul hp hq) (fits_mul hq hp)
    intro a _
    simp [eval_mul,Int.mul_comm]
  rw [eq,zeroPair,zero_product hq hp]
  simp [pairing]

theorem compatible_single {n : Nat} {outside : FormCNF} {s : Bits}
    (ho : FormBounded n outside) (h : keep (suffixKernel n outside) s=true) :
    Compatible n outside [(s,1)] := by
  apply kept_compatible ho
  intro t ht
  have e : t=(s,1) := by simpa using ht
  subst t
  exact h

theorem retained_coefficient {n : Nat} {t : ClauseTree} {outside : FormCNF} {s : Bits}
    (ht : FormBounded n t.flatten) (ho : FormBounded n outside)
    (hs : s.length=n) (h : keep (suffixKernel n outside) s=true) :
    coefficient s (t.contract n outside)=coefficient s (t.full n) := by
  have fit : BooleanPolynomial.Fits n [(s,1)] := by
    intro v hv
    have e : v=(s,1) := by simpa using hv
    subst v
    exact hs
  have e := contextual_exact ht ho fit (compatible_single ho h)
  rw [zero_pair_single (contract_fits ht outside) hs,zero_pair_single (full_fits ht) hs] at e
  exact e

theorem retained_interval {n : Nat} {t : ClauseTree} {outside : FormCNF}
    (ht : FormBounded n t.flatten) (ho : FormBounded n outside) {v : BooleanPolynomial.Term}
    (hv : v∈t.contract n outside) :
    -((2:Int)^degree t.flatten)≤v.2 ∧ v.2≤(2:Int)^degree t.flatten := by
  have len := contract_fits ht outside v hv
  have h := retained_coefficient ht ho len (contract_kept n t outside v hv)
  have empty : Bounded n ([] : System) := by intro r hr; contradiction
  have eq : coefficient v.1 (t.full n)=coefficient v.1 (numerator n [] t.flatten) := by
    apply coefficient_ext len (full_fits ht) (numerator_fits empty ht)
    intro a _
    rw [full_eval,numerator,eval_mul,rowProduct,eval_constant,Int.one_mul]
  have b := coefficient_interval empty ht len
  change -((2:Int)^(0+degree t.flatten))≤coefficient v.1 (numerator n [] t.flatten) ∧
    coefficient v.1 (numerator n [] t.flatten)≤(2:Int)^(0+degree t.flatten) at b
  rw [Nat.zero_add,←eq,←h,BooleanPolynomial.coefficient_unique (contract_unique n t outside) hv] at b
  exact b

def treeZero (n : Nat) (t : ClauseTree) : Int :=
  coefficient (List.replicate n false) (t.contract n [])

theorem tree_zero_exact {n : Nat} {t : ClauseTree} (ht : FormBounded n t.flatten) :
    treeZero n t=zeroMode n [] t.flatten := by
  have empty : FormBounded n ([] : FormCNF) := by intro c h; contradiction
  have hz : keep (suffixKernel n []) (List.replicate n false)=true := by
    have h := keep_compatible empty (compatible_constant n [] 1)
    exact h (List.replicate n false,1) (by simp [constant])
  unfold treeZero zeroMode
  rw [retained_coefficient ht empty (by simp) hz]
  apply coefficient_ext (by simp) (full_fits ht)
    (numerator_fits (by intro r h; contradiction) ht)
  intro a _
  rw [full_eval,numerator,eval_mul,rowProduct,eval_constant,Int.one_mul]

def treeCount (n : Nat) (t : ClauseTree) : Int :=
  ((2:Int)^n*treeZero n t)/((2:Int)^degree t.flatten)

theorem tree_count_exact {n : Nat} {t : ClauseTree} (ht : FormBounded n t.flatten) :
    treeCount n t=Int.ofNat (countForms n [] t.flatten) := by
  unfold treeCount
  rw [tree_zero_exact ht]
  simpa [count] using count_exact (rs:=[]) (by intro r h; contradiction) ht

theorem test_perm {f g : FormCNF} (h : f.Perm g) (a : Bits) :
    testForms f a=testForms g a := by
  apply Bool.eq_iff_iff.mpr
  simp only [testForms,List.all_eq_true]
  exact ⟨fun q c hc => q c (h.mem_iff.mpr hc),fun q c hc => q c (h.mem_iff.mp hc)⟩

theorem perm_count {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (h : f.Perm g) :
    countForms n [] f=countForms n [] g := by
  have hg : FormBounded n g := fun c hc => hf c (h.mem_iff.mpr hc)
  rw [count_forms_exact (by intro r h; contradiction) hf,
    count_forms_exact (by intro r h; contradiction) hg]
  apply congrArg List.length
  unfold accepted
  apply List.filter_congr
  intro a _
  rw [test_perm h]

theorem tree_count_perm {n : Nat} {f : FormCNF} {t : ClauseTree}
    (hf : FormBounded n f) (h : f.Perm t.flatten) :
    treeCount n t=Int.ofNat (countForms n [] f) := by
  have ht : FormBounded n t.flatten := fun c hc => hf c (h.mem_iff.mpr hc)
  rw [tree_count_exact ht,perm_count hf h]

end PvsNP.CNF.Affine.Fourier
