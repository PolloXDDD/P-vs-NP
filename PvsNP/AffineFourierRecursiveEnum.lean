import PvsNP.AffineFourierRecursiveTree

/-! Charge candidate predicate evaluations in an explicit quotient
enumerator. Each recursive call returns its count and its charge
together; the sum of charges does not include Gaussian algebra. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

structure EnumMeasured where
  count : Nat
  queries : Nat
  deriving Repr

def EnumMeasured.plus (a b : EnumMeasured) : EnumMeasured :=
  ⟨a.count+b.count,a.queries+b.queries⟩

def EnumMeasured.product (d : Nat) (a b : EnumMeasured) : EnumMeasured :=
  ⟨a.count*b.count/2^d,a.queries+b.queries⟩

def enumLeaf (n : Nat) (f : FormCNF) : EnumMeasured :=
  match buildPlan n (homogeneous f) with
  | none => ⟨0,0⟩
  | some p =>
    let ws := words (pivotCount p)
    let q := quotientFormula p f
    ⟨2^p.freeCount*(ws.filter (testForms q)).length,ws.length⟩

theorem enum_leaf_count (n : Nat) (f : FormCNF) :
    (enumLeaf n f).count=enumQuotientCount n f := by
  unfold enumLeaf enumQuotientCount
  cases buildPlan n (homogeneous f) <;> rfl

theorem enum_leaf_queries (n : Nat) (f : FormCNF) :
    (enumLeaf n f).queries=enumQuotientQueries n f := by
  unfold enumLeaf enumQuotientQueries
  cases buildPlan n (homogeneous f) <;> rfl

def aggregateEnum (k : Bits → EnumMeasured) : List Bits → EnumMeasured
  | [] => ⟨0,0⟩
  | w::ws => (k w).plus (aggregateEnum k ws)

theorem aggregate_enum_count (k : Bits → EnumMeasured) (ws : List Bits) :
    (aggregateEnum k ws).count=(ws.map fun w => (k w).count).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (k w).count+(aggregateEnum k ws).count=_
    rw [ih]
    rfl

theorem aggregate_enum_queries (k : Bits → EnumMeasured) (ws : List Bits) :
    (aggregateEnum k ws).queries=(ws.map fun w => (k w).queries).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (k w).queries+(aggregateEnum k ws).queries=_
    rw [ih]
    rfl

def recursiveEnum : Nat → Nat → ClauseTree → EnumMeasured
  | 0,n,t => enumLeaf n t.flatten
  | _+1,n,.empty => enumLeaf n []
  | _+1,n,.leaf c => enumLeaf n [c]
  | fuel+1,n,.node l r =>
    match fiberPlan n l.flatten r.flatten with
    | none => enumLeaf n (l.flatten++r.flatten)
    | some p =>
      aggregateEnum (fun w => EnumMeasured.product p.freeCount
        (recursiveEnum fuel p.freeCount (fiberTree p w l))
        (recursiveEnum fuel p.freeCount (fiberTree p w r)))
        (words (pivotCount p))

theorem recursive_enum_exact (fuel : Nat) {n : Nat} {t : ClauseTree}
    (hf : FormBounded n t.flatten) :
    (recursiveEnum fuel n t).count=countForms n [] t.flatten := by
  induction fuel generalizing n t with
  | zero => exact (enum_leaf_count n t.flatten).trans (enum_quotient_exact hf)
  | succ fuel ih =>
    cases t with
    | empty => exact (enum_leaf_count n []).trans (enum_quotient_exact hf)
    | leaf c => exact (enum_leaf_count n [c]).trans (enum_quotient_exact hf)
    | node l r =>
      have hl := bounded_left hf
      have hr := bounded_right hf
      simp only [recursiveEnum]
      cases ep : fiberPlan n l.flatten r.flatten with
      | none => exact (enum_leaf_count n _).trans (enum_quotient_exact hf)
      | some p =>
        obtain ⟨hp,width,_,_⟩ := fiber_plan_info hl hr ep
        rw [aggregate_enum_count,←fiber_sum_count hp width hf]
        unfold fiberCountList
        apply congrArg List.sum
        apply List.map_congr_left
        intro w _
        have h1 : FormBounded p.freeCount (fiberTree p w l).flatten := by
          rw [fiber_tree_flatten]; exact fiber_formula_bounded hp w _
        have h2 : FormBounded p.freeCount (fiberTree p w r).flatten := by
          rw [fiber_tree_flatten]; exact fiber_formula_bounded hp w _
        change (recursiveEnum fuel p.freeCount (fiberTree p w l)).count*
          (recursiveEnum fuel p.freeCount (fiberTree p w r)).count/2^p.freeCount=_
        rw [ih h1,ih h2,fiber_tree_flatten,fiber_tree_flatten,
          ←fiber_count_product hl hr ep w,Nat.mul_comm,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
        rfl

end PvsNP.CNF.Affine.Fourier
