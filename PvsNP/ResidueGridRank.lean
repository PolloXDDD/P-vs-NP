import PvsNP.ResidueTriangular
import PvsNP.CutRank.Grid

/-! Extend the existing grid triangular-minor argument to exact
indicator residues over every modulus p>1. The old nonzero-support
theorem required an integral domain; exact unit diagonals allow the
new residue-combination argument without that restriction. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube.ResidueRank
open DecisionDiagram
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open BooleanPolynomial (Congruent)

def exactSupport (p : Nat) (ts : List (CutRank.Term Bits Bits Int))
    (f : Formula) (pre post : List Nat) : Prop :=
  ∀ a : Nat → Bool,Congruent (p:Int) (CutRank.value ts (pre.map a) (post.map a))
    (indicator (f.all (fun c => InterfaceTable.clauseTest c a)))

theorem clause_tests_sat (f : Formula) (a : Nat → Bool) :
    (f.all (fun c => InterfaceTable.clauseTest c a))=true ↔ Residual.satisfies a f := by
  simp [List.all_eq_true,InterfaceTable.clauseTest_exact,Residual.satisfies,VariableElimination.holds]

def indexTerms (ts : List (CutRank.Term Bits Bits Int))
    (row col : Nat → Bits) : List Term :=
  ts.map fun t => ⟨fun i => t.left (row i),fun j => t.right (col j)⟩

theorem index_matrix (ts : List (CutRank.Term Bits Bits Int)) (row col : Nat → Bits) (i j : Nat) :
    matrix (indexTerms ts row col) i j=CutRank.value ts (row i) (col j) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.left (row i)*t.right (col j)+matrix (indexTerms ts row col) i j=_
    rw [ih,CutRank.value]

theorem induced_matching_residue {p : Nat} (hp : 1<p)
    (ts : List (CutRank.Term Bits Bits Int)) {es ms : List Edge} {pre post : List Nat}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (ac : Across pre post ms) (disj : ∀ i∈post,i∉pre)
    (ind : Induced es ms) (correct : exactSupport p ts (graphFormula es) pre post) :
    2^ms.length≤ts.length := by
  let ws := ParityProjection.words ms.length
  let assign := fun i : Nat => graphAssignment ms (ws[i]?.getD [])
  let row := fun i : Nat => pre.map (assign i)
  let col := fun i : Nat => post.map (assign i)
  let xs := indexTerms ts row col
  have len : ws.length=2^ms.length := ParityProjection.words_length _
  have diag : ∀ i<ws.length,Congruent (p:Int) (matrix xs i i) 1 := by
    intro i hi
    have e : assign i=graphAssignment ms ws[i] := by simp [assign,List.getElem?_eq_getElem hi]
    have sat := graph_assignment_sat ln rn (ParityProjection.word_length (List.getElem_mem hi))
      (fun j hj => across_disjoint ac disj hj) ind
    have yes := (clause_tests_sat (graphFormula es) (assign i)).mpr (e.symm ▸ sat)
    have c := correct (assign i)
    rw [yes] at c
    rw [index_matrix]
    exact c
  have upper : ∀ j<ws.length,∀ i<j,Congruent (p:Int) (matrix xs i j) 0 := by
    intro j hj i hij
    have hi : i<ws.length := by omega
    have no := (List.pairwise_iff_getElem.mp (CutRank.words_triangular ms.length)) i j hi hj hij
    have ea : assign i=graphAssignment ms ws[i] := by simp [assign,List.getElem?_eq_getElem hi]
    have eb : assign j=graphAssignment ms ws[j] := by simp [assign,List.getElem?_eq_getElem hj]
    let a := mixed pre (assign i) (assign j)
    have unsat : ¬ Residual.satisfies a (graphFormula es) := by
      intro sat
      unfold a at sat
      rw [ea,eb] at sat
      exact no (CutRank.mixed_includes ln rn
        (ParityProjection.word_length (List.getElem_mem hi))
        (ParityProjection.word_length (List.getElem_mem hj)) ac disj ind sat)
    have bad : (graphFormula es).all (fun c => InterfaceTable.clauseTest c a)=false := by
      cases b : (graphFormula es).all (fun c => InterfaceTable.clauseTest c a)
      · rfl
      · exact False.elim (unsat ((clause_tests_sat _ _).mp b))
    have e := correct a
    rw [bad] at e
    unfold a at e
    rw [mixed_pre,mixed_post disj] at e
    rw [index_matrix]
    exact e
  have lower := upper_triangular_rank_lower hp diag upper
  simpa [len,xs,indexTerms] using lower

theorem grid_balanced_residue {p n : Nat} (hp : 1<p) {pre post : List Nat}
    (pos : 0<n) (cut : CutRank.Cut n pre post)
    (ts : List (CutRank.Term Bits Bits Int))
    (h : exactSupport p ts (CutRank.grid n) pre post) :
    2^((n+7)/8)≤ts.length := by
  obtain ⟨ms,size,ln,rn,ac,ind⟩ := CutRank.matching_at_cut pos cut
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show (n+7)/8≤ms.length by omega))
    (induced_matching_residue hp ts ln rn ac cut.disjoint ind h)

theorem grid_all_orders_residue {p n : Nat} (hp : 1<p) {xs : List Nat}
    (hn : 2≤n) (valid : Grid.Order n xs) (ts : List (CutRank.Term Bits Bits Int))
    (h : exactSupport p ts (CutRank.grid n) (xs.take (n*n/2)) (xs.drop (n*n/2))) :
    2^((n+7)/8)≤ts.length :=
  grid_balanced_residue hp (by omega) (CutRank.midpoint hn valid) ts h

theorem no_poly_residue_support (coef degree threshold : Nat) :
    ∃ n,threshold≤n ∧ 2≤n ∧
      ∀ p : Nat,1<p → ∀ pre post,CutRank.Cut n pre post →
        ∀ ts : List (CutRank.Term Bits Bits Int),exactSupport p ts (CutRank.grid n) pre post →
          coef*((formulaCode (CutRank.grid n)).length+1)^degree<ts.length := by
  obtain ⟨n,large,hn,lt⟩ := CutRank.grid_growth coef degree threshold
  refine ⟨n,large,hn,?_⟩
  intro p hp pre post cut ts h
  exact Nat.lt_of_lt_of_le lt (grid_balanced_residue hp (by omega) cut ts h)

end PvsNP.CNF.RankCube.ResidueRank
