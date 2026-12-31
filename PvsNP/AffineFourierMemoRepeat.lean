import PvsNP.AffineFourierMemoKeys

/-! An all-size family separates the uncompressed charged profile
from exact memoization. A perfect tree of repeated clauses has
the same observable rank as one clause. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def repeatLeaf : Nat → List FormLiteral → ClauseTree
  | 0,c => .leaf c
  | d+1,c => .node (repeatLeaf d c) (repeatLeaf d c)

theorem repeat_leaf_bounded {n : Nat} {c : List FormLiteral} (hc : FormBounded n [c]) (d : Nat) :
    FormBounded n (repeatLeaf d c).flatten := by
  induction d with
  | zero => exact hc
  | succ d ih => exact bounded_cat ih ih

theorem repeat_leaf_count (d : Nat) (c : List FormLiteral) :
    (repeatLeaf d c).flatten.length=2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [repeatLeaf,ClauseTree.flatten,List.length_append]
    rw [ih,Nat.pow_succ,Nat.mul_two]

theorem observable_duplicate {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    observableRank n (f++f)=observableRank n f := by
  obtain ⟨p,ep,hp,eqp⟩ := suffix_exists hf
  obtain ⟨q,eq,hq,eqq⟩ := suffix_exists (bounded_cat hf hf)
  have e : Equiv n p.basis q.basis := by
    intro a len
    rw [eqp a len,eqq a len,homogeneous_append,model_append]
    exact ⟨fun m => ⟨m,m⟩,And.left⟩
  have key := (canonical_iff hp.1 hq.1).mpr e
  rw [hp.2,hq.2] at key
  have dim := congrArg Key.free (Option.some.inj key)
  have a := observable_rank_identity hf
  have b := observable_rank_identity (bounded_cat hf hf)
  rw [ep,nullity] at a
  rw [eq,nullity] at b
  omega

theorem repeat_leaf_rank {n : Nat} {c : List FormLiteral} (hc : FormBounded n [c]) (d : Nat) :
    observableRank n (repeatLeaf d c).flatten=observableRank n [c] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change observableRank n ((repeatLeaf d c).flatten++(repeatLeaf d c).flatten)=_
    rw [observable_duplicate (repeat_leaf_bounded hc d),ih]

theorem identical_cut_rank {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    cutRank n [] f f=observableRank n f := by
  have e := cut_observable_identity hf hf
  rw [observable_duplicate hf] at e
  omega

def fiberClause (p : Plan) (w : Bits) (c : List FormLiteral) : List FormLiteral :=
  c.map (fun l => pullLiteral (fiberDirection p) (shiftLiteral (representative p w) l))

theorem fiber_repeat_leaf (p : Plan) (w : Bits) (d : Nat) (c : List FormLiteral) :
    fiberTree p w (repeatLeaf d c)=repeatLeaf d (fiberClause p w c) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ClauseTree.node (fiberTree p w (repeatLeaf d c)) (fiberTree p w (repeatLeaf d c))=_
    rw [ih]
    rfl

theorem fiber_clause_bounded {n : Nat} {p : Plan} (hp : (fiberDirection p).Valid n)
    (w : Bits) (c : List FormLiteral) : FormBounded p.freeCount [fiberClause p w c] := by
  have h := fiber_formula_bounded hp w [c]
  simpa [fiberFormula,pullFormula,shiftFormula,fiberClause,List.map_map,Function.comp_def] using h

theorem memo_single_identical (strong : Bool) (p : Plan) (t : ClauseTree) (k : ClauseTree → MemoMeasured) (w : Bits) :
    (memoFibers strong p t t k [w] []).1.queries=(k (fiberTree p w t)).queries := by
  simp [memoFibers,memoQuery,MemoMeasured.fiber,MemoMeasured.plus,MemoMeasured.no]

/-- A repeated clause whose observable rank is zero uses exactly
one newly executed predicate evaluation, at every repetition
depth and at every recursion fuel. -/
theorem memo_repeat_zero (strong : Bool) (fuel d n : Nat) (c : List FormLiteral)
    (hc : FormBounded n [c]) (rank : observableRank n [c]=0) :
    (memoRecursive strong fuel n (repeatLeaf d c)).queries=1 := by
  induction fuel generalizing d n c with
  | zero =>
    change (memoEnumLeaf n (repeatLeaf d c).flatten).queries=1
    rw [memo_enum_leaf_queries,enum_leaf_queries,enum_quotient_queries (repeat_leaf_bounded hc d),
      repeat_leaf_rank hc d,rank]
  | succ fuel ih =>
    cases d with
    | zero =>
      change (memoEnumLeaf n [c]).queries=1
      rw [memo_enum_leaf_queries,enum_leaf_queries,enum_quotient_queries hc,rank]
    | succ d =>
      let t := repeatLeaf d c
      have ht : FormBounded n t.flatten := repeat_leaf_bounded hc d
      obtain ⟨p,ep⟩ := fiber_plan_exists ht ht
      obtain ⟨hp,width,pc,_⟩ := fiber_plan_info ht ht ep
      have rt : observableRank n t.flatten=0 := (repeat_leaf_rank hc d).trans rank
      have zb : pivotCount p=0 := pc.trans ((identical_cut_rank ht).trans rt)
      change (memoRecursive strong (fuel+1) n (.node t t)).queries=1
      simp only [memoRecursive,ep,zb,words]
      rw [memo_single_identical,show fiberTree p [] t=repeatLeaf d (fiberClause p [] c) from fiber_repeat_leaf p [] d c]
      have hr := (conditional_rank_dimensions ht ht ep []).1
      rw [zb,Nat.add_zero,rt,←fiber_tree_flatten,
        show fiberTree p [] t=repeatLeaf d (fiberClause p [] c) from fiber_repeat_leaf p [] d c,
        repeat_leaf_rank (fiber_clause_bounded hp [] c) d] at hr
      exact ih d p.freeCount (fiberClause p [] c) (fiber_clause_bounded hp [] c) hr

/-- Without memoization each rank-zero repeated subtree is still
visited separately. Its exact charge is the number of reached
leaves, even though every leaf has the same constant predicate. -/
theorem profile_repeat_zero (fuel d n : Nat) (c : List FormLiteral)
    (hc : FormBounded n [c]) (rank : observableRank n [c]=0) :
    recursiveProfile fuel n (repeatLeaf d c)=2^min fuel d := by
  induction fuel generalizing d n c with
  | zero =>
    change enumQuotientQueries n (repeatLeaf d c).flatten=_
    rw [enum_quotient_queries (repeat_leaf_bounded hc d),repeat_leaf_rank hc d,rank,Nat.zero_min]
  | succ fuel ih =>
    cases d with
    | zero =>
      change enumQuotientQueries n [c]=_
      rw [enum_quotient_queries hc,rank,Nat.min_zero]
    | succ d =>
      let t := repeatLeaf d c
      have ht : FormBounded n t.flatten := repeat_leaf_bounded hc d
      obtain ⟨p,ep⟩ := fiber_plan_exists ht ht
      obtain ⟨hp,width,pc,_⟩ := fiber_plan_info ht ht ep
      have rt : observableRank n t.flatten=0 := (repeat_leaf_rank hc d).trans rank
      have zb : pivotCount p=0 := pc.trans ((identical_cut_rank ht).trans rt)
      have hr := (conditional_rank_dimensions ht ht ep []).1
      rw [zb,Nat.add_zero,rt,←fiber_tree_flatten,
        show fiberTree p [] t=repeatLeaf d (fiberClause p [] c) from fiber_repeat_leaf p [] d c,
        repeat_leaf_rank (fiber_clause_bounded hp [] c) d] at hr
      change recursiveProfile (fuel+1) n (.node t t)=_
      simp only [recursiveProfile,ep,zb,Nat.pow_zero,List.replicate_zero,Nat.one_mul]
      rw [show fiberTree p [] t=repeatLeaf d (fiberClause p [] c) from fiber_repeat_leaf p [] d c,
        ih d p.freeCount (fiberClause p [] c) (fiber_clause_bounded hp [] c) hr,
        Nat.succ_min_succ,Nat.pow_succ,Nat.mul_two]

theorem two_repeated_fiber_keys (strong : Bool) (p : Plan) (t : ClauseTree)
    (rank : pivotCount p=1) :
    (queriedKeys strong p t t (words (pivotCount p))).eraseDups.length≤2 := by
  let a := memoKey strong p.freeCount (fiberTree p [false] t).flatten
  let b := memoKey strong p.freeCount (fiberTree p [true] t).flatten
  have eq : queriedKeys strong p t t (words (pivotCount p))=[a,a,b,b] := by
    rw [rank]
    rfl
  rw [eq]
  have h := (PvsNP.CutRank.nodup_unique [a,a,b,b]).length_le_of_subset
    (l₂:=[a,b]) (by intro v hv; simp [List.mem_eraseDups] at hv ⊢; exact hv)
  exact h

/-- For every depth, duplicate rank-one clauses need at most two
new predicate evaluations with memoization. The theorem concerns
the actual measured solver, not a hypothetical bound. -/
theorem memo_repeat_rank_one (strong : Bool) (fuel d n : Nat) (c : List FormLiteral)
    (hc : FormBounded n [c]) (rank : observableRank n [c]=1) :
    (memoRecursive strong (fuel+1) n (repeatLeaf (d+1) c)).queries≤2 := by
  let t := repeatLeaf d c
  have ht : FormBounded n t.flatten := repeat_leaf_bounded hc d
  obtain ⟨p,ep⟩ := fiber_plan_exists ht ht
  obtain ⟨hp,_,pc,_⟩ := fiber_plan_info ht ht ep
  have rt : observableRank n t.flatten=1 := (repeat_leaf_rank hc d).trans rank
  have one : pivotCount p=1 := pc.trans ((identical_cut_rank ht).trans rt)
  have each : ∀ w : Bits,(memoRecursive strong fuel p.freeCount (fiberTree p w t)).queries=1 := by
    intro w
    have hr := (conditional_rank_dimensions ht ht ep w).1
    rw [one,rt,←fiber_tree_flatten,
      show fiberTree p w t=repeatLeaf d (fiberClause p w c) from fiber_repeat_leaf p w d c,
      repeat_leaf_rank (fiber_clause_bounded hp w c) d] at hr
    rw [show fiberTree p w t=repeatLeaf d (fiberClause p w c) from fiber_repeat_leaf p w d c]
    exact memo_repeat_zero strong fuel d p.freeCount (fiberClause p w c)
      (fiber_clause_bounded hp w c) (by omega)
  change (memoRecursive strong (fuel+1) n (.node t t)).queries≤2
  simp only [memoRecursive,ep]
  have h := memo_fibers_distinct_budget strong p t t (memoRecursive strong fuel p.freeCount)
    (words (pivotCount p)) 1 (by intro w hw; simp [each])
  rw [Nat.one_mul] at h
  exact Nat.le_trans h (two_repeated_fiber_keys strong p t one)

/-- The corresponding uncompressed profile grows with repetition,
even though the rank-one formula has only one observable. -/
theorem profile_repeat_rank_one (fuel d n : Nat) (c : List FormLiteral)
    (hc : FormBounded n [c]) (rank : observableRank n [c]=1) :
    recursiveProfile (fuel+1) n (repeatLeaf (d+1) c)=2^(min fuel d+2) := by
  let t := repeatLeaf d c
  have ht : FormBounded n t.flatten := repeat_leaf_bounded hc d
  obtain ⟨p,ep⟩ := fiber_plan_exists ht ht
  obtain ⟨hp,_,pc,_⟩ := fiber_plan_info ht ht ep
  have rt : observableRank n t.flatten=1 := (repeat_leaf_rank hc d).trans rank
  have one : pivotCount p=1 := pc.trans ((identical_cut_rank ht).trans rt)
  let w := List.replicate (pivotCount p) false
  have hr := (conditional_rank_dimensions ht ht ep w).1
  rw [one,rt,←fiber_tree_flatten,
    show fiberTree p w t=repeatLeaf d (fiberClause p w c) from fiber_repeat_leaf p w d c,
    repeat_leaf_rank (fiber_clause_bounded hp w c) d] at hr
  change recursiveProfile (fuel+1) n (.node t t)=_
  simp only [recursiveProfile,ep]
  change 2^pivotCount p*(recursiveProfile fuel p.freeCount (fiberTree p w t)+
    recursiveProfile fuel p.freeCount (fiberTree p w t))=_
  rw [show fiberTree p w t=repeatLeaf d (fiberClause p w c) from fiber_repeat_leaf p w d c,
    profile_repeat_zero fuel d p.freeCount (fiberClause p w c) (fiber_clause_bounded hp w c) (by omega),one]
  rw [Nat.pow_add]
  simp only [Nat.pow_one]
  omega

theorem repeat_leaf_test (d : Nat) (c : List FormLiteral) (a : Bits) :
    testForms (repeatLeaf d c).flatten a=testForms [c] a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change testForms ((repeatLeaf d c).flatten++(repeatLeaf d c).flatten) a=_
    rw [test_forms_append,ih,Bool.and_self]

theorem repeat_leaf_exact_count {n : Nat} {c : List FormLiteral} (hc : FormBounded n [c]) (d : Nat) :
    countForms n [] (repeatLeaf d c).flatten=countForms n [] [c] := by
  rw [count_forms_exact (by intro r hr; contradiction) (repeat_leaf_bounded hc d),
    count_forms_exact (by intro r hr; contradiction) hc]
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  rw [repeat_leaf_test]

theorem first_unit_bounded (n : Nat) : FormBounded (n+1) [unitClause [true]] := by
  intro c hc l hl
  have eq : c=unitClause [true] := by simpa using hc
  subst c
  have e : l=(([true],false),false) := by simpa [unitClause] using hl
  subst l
  simp

theorem free_plan_pivots (n : Nat) : pivotCount (Frontier.freePlan n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem first_unit_rank (n : Nat) : observableRank (n+1) [unitClause [true]]=1 := by
  change (match buildPlan (n+1) [([true],false)] with
    | none => n+1
    | some p => pivotCount p)=1
  rw [Frontier.build_first_false]
  change pivotCount (Frontier.freePlan n)+1=1
  rw [free_plan_pivots]

theorem first_unit_count (n : Nat) : countForms (n+1) [] [unitClause [true]]=2^n := by
  rw [count_forms_exact (by intro r hr; contradiction) (first_unit_bounded n)]
  have et : ∀ a : Bits,testForms [unitClause [true]] (false::a)=true := by
    intro a
    simp [testForms,unitClause,evalForm,dot]
  have ef : ∀ a : Bits,testForms [unitClause [true]] (true::a)=false := by
    intro a
    simp [testForms,unitClause,evalForm,dot]
  simp only [accepted,systemTest,List.all_nil,Bool.true_and,words,List.filter_append,List.length_append,
    List.filter_map,List.length_map,Function.comp_def,et,ef]
  have a : (words n).filter (fun _ => true)=words n := List.filter_eq_self.mpr (by intro x hx; rfl)
  have b : (words n).filter (fun _ => false)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v h
    exact Bool.noConfusion (List.mem_filter.mp h).2
  rw [a,b,List.length_nil,Nat.add_zero,ParityProjection.words_length]

/-- With full recursion on 2^(d+1) copies of a first-coordinate
unit, the uncompressed solver makes twice that many predicate
evaluations. The memoized solver needs at most two and is exact. -/
theorem repeated_first_unit (strong : Bool) (n d : Nat) :
    let t := repeatLeaf (d+1) (unitClause [true])
    (memoRecursive strong (d+1) (n+1) t).solved.count=2^n ∧
    (memoRecursive strong (d+1) (n+1) t).queries≤2 ∧
    recursiveProfile (d+1) (n+1) t=2^(d+2) := by
  have hc := first_unit_bounded n
  have h := memo_recursive_correct strong (d+1) (repeat_leaf_bounded hc (d+1))
  refine ⟨h.1.trans ((repeat_leaf_exact_count hc _).trans (first_unit_count n)),
    memo_repeat_rank_one strong d d (n+1) _ hc (first_unit_rank n),?_⟩
  rw [profile_repeat_rank_one d d (n+1) _ hc (first_unit_rank n),Nat.min_self]

end PvsNP.CNF.Affine.Fourier
