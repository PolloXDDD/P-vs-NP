import PvsNP.AffineFourierRecursiveProfile

/-! Count and select a witness from the same finite quotient scan.
The measured result records newly executed predicate evaluations
and successful memo lookups, not total bit operations. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

structure MemoMeasured where
  solved : Solved
  queries : Nat
  hits : Nat
  deriving Repr

def MemoMeasured.no : MemoMeasured := ⟨Solved.no,0,0⟩

def MemoMeasured.plus (a b : MemoMeasured) : MemoMeasured :=
  ⟨addFiber a.solved b.solved,a.queries+b.queries,a.hits+b.hits⟩

def MemoMeasured.fiber (p : Plan) (w : Bits) (f g : FormCNF) (a b : MemoMeasured) : MemoMeasured :=
  ⟨fiberCombine p w f g a.solved b.solved,a.queries+b.queries,a.hits+b.hits⟩

def memoEnumLeaf (n : Nat) (f : FormCNF) : MemoMeasured :=
  match buildPlan n (homogeneous f) with
  | none => MemoMeasured.no
  | some p =>
    let ws := words (pivotCount p)
    let good := ws.filter (testForms (quotientFormula p f))
    ⟨⟨2^p.freeCount*good.length,good.head?.map (representative p)⟩,ws.length,0⟩

theorem memo_enum_leaf_correct {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    (memoEnumLeaf n f).solved.Correct n [] f := by
  obtain ⟨p,ep⟩ := quotient_plan_exists hf
  have width := (plan_sound (homogeneous_bounded hf) ep).1
  unfold memoEnumLeaf
  rw [ep]
  let good := (words (pivotCount p)).filter (testForms (quotientFormula p f))
  have eq : good.length=countForms (pivotCount p) [] (quotientFormula p f) := by
    rw [count_forms_exact (by intro r hr; contradiction) (quotient_bound p f)]
    simp [good,accepted,systemTest]
  refine ⟨?_,?_,?_⟩
  · change 2^p.freeCount*good.length=countForms n [] f
    rw [eq,quotient_count hf ep]
  · intro a e
    change good.head?.map (representative p)=some a at e
    cases q : good.head? with
    | none => simp [q] at e
    | some w =>
      simp only [q,Option.map_some,Option.some.injEq] at e
      subst a
      have wm : w∈good := by
        have h : ∀ xs : List Bits,xs.head?=some w → w∈xs := by
          intro xs e
          cases xs with
          | nil => contradiction
          | cons x xs =>
            cases e
            exact List.mem_cons_self
        exact h good q
      obtain ⟨_,ok⟩ := List.mem_filter.mp wm
      exact ⟨(representative_length p w).trans width,rfl,(quotient_test p f w) ▸ ok⟩
  · change good.head?.map (representative p)=none ↔ 2^p.freeCount*good.length=0
    cases good <;> simp [Nat.mul_eq_zero]

theorem memo_enum_leaf_queries (n : Nat) (f : FormCNF) :
    (memoEnumLeaf n f).queries=(enumLeaf n f).queries := by
  unfold memoEnumLeaf enumLeaf
  cases buildPlan n (homogeneous f) <;> rfl

end PvsNP.CNF.Affine.Fourier
