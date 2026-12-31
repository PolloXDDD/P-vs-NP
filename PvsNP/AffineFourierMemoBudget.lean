import PvsNP.AffineFourierMemoRecursive

/-! Memoization never increases the number of actual quotient
predicate evaluations relative to the corresponding uncompressed
tree recursion. Key computation and lookup are separate costs. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

theorem memo_query_bound (strong : Bool) (n : Nat) (k : ClauseTree → MemoMeasured)
    (t : ClauseTree) (table : MemoTable) :
    (memoQuery strong n k t table).1.queries≤(k t).queries := by
  simp only [memoQuery]
  cases table.find? (fun e => e.1==memoKey strong n t.flatten) <;> simp

theorem memo_fibers_budget (strong : Bool) (p : Plan) (l r : ClauseTree)
    (k : ClauseTree → MemoMeasured) (fuel : Nat)
    (hk : ∀ t,(k t).queries≤recursiveProfile fuel p.freeCount t)
    (ws : List Bits) (table : MemoTable) :
    (memoFibers strong p l r k ws table).1.queries≤ws.length*
      (recursiveProfile fuel p.freeCount (fiberTree p [] l)+
        recursiveProfile fuel p.freeCount (fiberTree p [] r)) := by
  induction ws generalizing table with
  | nil => simp [memoFibers,MemoMeasured.no]
  | cons w ws ih =>
    let x := memoQuery strong p.freeCount k (fiberTree p w l) table
    let y := memoQuery strong p.freeCount k (fiberTree p w r) x.2
    have a := Nat.le_trans (memo_query_bound strong p.freeCount k (fiberTree p w l) table)
      (hk (fiberTree p w l))
    have b := Nat.le_trans (memo_query_bound strong p.freeCount k (fiberTree p w r) x.2)
      (hk (fiberTree p w r))
    change x.1.queries≤recursiveProfile fuel p.freeCount (fiberTree p w l) at a
    change y.1.queries≤recursiveProfile fuel p.freeCount (fiberTree p w r) at b
    rw [recursive_profile_masks fuel _ (same_masks_fiber p w [] (same_masks_refl l))] at a
    rw [recursive_profile_masks fuel _ (same_masks_fiber p w [] (same_masks_refl r))] at b
    have c := ih y.2
    change x.1.queries+y.1.queries+(memoFibers strong p l r k ws y.2).1.queries≤_
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem memo_recursive_queries_bound (strong : Bool) (fuel n : Nat) (t : ClauseTree) :
    (memoRecursive strong fuel n t).queries≤recursiveProfile fuel n t := by
  induction fuel generalizing n t with
  | zero => rw [memoRecursive,memo_enum_leaf_queries,enum_leaf_queries,recursiveProfile]; exact Nat.le_refl _
  | succ fuel ih =>
    cases t with
    | empty => rw [memoRecursive,memo_enum_leaf_queries,enum_leaf_queries,recursiveProfile]; exact Nat.le_refl _
    | leaf c => rw [memoRecursive,memo_enum_leaf_queries,enum_leaf_queries,recursiveProfile]; exact Nat.le_refl _
    | node l r =>
      simp only [memoRecursive,recursiveProfile]
      cases ep : fiberPlan n l.flatten r.flatten with
      | none => rw [memo_enum_leaf_queries,enum_leaf_queries]; exact Nat.le_refl _
      | some p =>
        have h := memo_fibers_budget strong p l r (memoRecursive strong fuel p.freeCount) fuel
          (ih _) (words (pivotCount p)) []
        rw [ParityProjection.words_length,
          recursive_profile_masks fuel _ (same_masks_fiber p [] (List.replicate (pivotCount p) false) (same_masks_refl l)),
          recursive_profile_masks fuel _ (same_masks_fiber p [] (List.replicate (pivotCount p) false) (same_masks_refl r))] at h
        exact h

theorem memo_recursive_no_more_queries (strong : Bool) (fuel n : Nat) (t : ClauseTree) :
    (memoRecursive strong fuel n t).queries≤(recursiveEnum fuel n t).queries := by
  rw [recursive_profile_exact]
  exact memo_recursive_queries_bound strong fuel n t

end PvsNP.CNF.Affine.Fourier
