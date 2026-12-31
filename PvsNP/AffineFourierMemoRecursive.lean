import PvsNP.AffineFourierMemoTable

/-! Reuse results across sibling calls and interface representatives
at each recursive node. The table is local to a fixed direction
cube and stores fully verified counts and witnesses. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def memoFibers (strong : Bool) (p : Plan) (l r : ClauseTree)
    (k : ClauseTree → MemoMeasured) : List Bits → MemoTable → MemoMeasured × MemoTable
  | [],table => (MemoMeasured.no,table)
  | w::ws,table =>
    let x := memoQuery strong p.freeCount k (fiberTree p w l) table
    let y := memoQuery strong p.freeCount k (fiberTree p w r) x.2
    let z := MemoMeasured.fiber p w l.flatten r.flatten x.1 y.1
    let tail := memoFibers strong p l r k ws y.2
    (z.plus tail.1,tail.2)

def MemoFiberInfo (n : Nat) (p : Plan) (f : FormCNF) (ws : List Bits)
    (z : MemoMeasured × MemoTable) : Prop :=
  z.1.solved.count=fiberCountList p f ws ∧
  (∀ a,z.1.solved.witness=some a → a.length=n ∧ testForms f a=true ∧ quotientSeed p a∈ws) ∧
  (z.1.solved.witness=none ↔ z.1.solved.count=0) ∧
  MemoValid p.freeCount z.2

theorem memo_fibers_info {n : Nat} {p : Plan} {l r : ClauseTree}
    (hl : FormBounded n l.flatten) (hr : FormBounded n r.flatten)
    (ep : fiberPlan n l.flatten r.flatten=some p) (strong : Bool)
    (k : ClauseTree → MemoMeasured)
    (hk : ∀ t,FormBounded p.freeCount t.flatten → (k t).solved.Correct p.freeCount [] t.flatten)
    (ws : List Bits) (fit : ∀ w∈ws,w.length=pivotCount p)
    (table : MemoTable) (hv : MemoValid p.freeCount table) :
    MemoFiberInfo n p (l.flatten++r.flatten) ws (memoFibers strong p l r k ws table) := by
  induction ws generalizing table with
  | nil => exact ⟨rfl,by intro a h; contradiction,by simp [memoFibers,MemoMeasured.no,Solved.no],hv⟩
  | cons w ws ih =>
    obtain ⟨hp,_,_,_⟩ := fiber_plan_info hl hr ep
    have h1 : FormBounded p.freeCount (fiberTree p w l).flatten := by
      rw [fiber_tree_flatten]; exact fiber_formula_bounded hp w _
    have h2 : FormBounded p.freeCount (fiberTree p w r).flatten := by
      rw [fiber_tree_flatten]; exact fiber_formula_bounded hp w _
    let x := memoQuery strong p.freeCount k (fiberTree p w l) table
    let y := memoQuery strong p.freeCount k (fiberTree p w r) x.2
    have ⟨hx,vx⟩ := memo_query_correct strong k h1 (hk _ h1) hv
    have ⟨hy,vy⟩ := memo_query_correct (table:=x.2) strong k h2 (hk _ h2) vx
    change x.1.solved.Correct p.freeCount [] (fiberTree p w l).flatten at hx
    change y.1.solved.Correct p.freeCount [] (fiberTree p w r).flatten at hy
    rw [fiber_tree_flatten] at hx hy
    let z := MemoMeasured.fiber p w l.flatten r.flatten x.1 y.1
    have hz : FiberCorrect n p w (l.flatten++r.flatten) z.solved :=
      fiber_combine_correct hl hr ep (fit w (by simp)) hx hy
    let tail := memoFibers strong p l r k ws y.2
    have ht : MemoFiberInfo n p (l.flatten++r.flatten) ws tail :=
      ih (fun v hv => fit v (by simp [hv])) y.2 vy
    change MemoFiberInfo n p (l.flatten++r.flatten) (w::ws) (z.plus tail.1,tail.2)
    refine ⟨?_,?_,?_,ht.2.2.2⟩
    · change z.solved.count+tail.1.solved.count=_
      rw [hz.1]
      rw [ht.1]
      rfl
    · intro a e
      change firstWitness z.solved.witness tail.1.solved.witness=some a at e
      cases ez : z.solved.witness with
      | none =>
        rw [ez] at e
        obtain ⟨len,yes,mem⟩ := ht.2.1 a e
        exact ⟨len,yes,List.mem_cons_of_mem _ mem⟩
      | some v =>
        rw [ez] at e
        change some v=some a at e
        cases e
        obtain ⟨len,yes,seed⟩ := hz.2.1 a ez
        exact ⟨len,yes,by rw [seed]; exact List.mem_cons_self⟩
    · change firstWitness z.solved.witness tail.1.solved.witness=none ↔
        z.solved.count+tail.1.solved.count=0
      rw [Nat.add_eq_zero_iff,←hz.2.2,←ht.2.2.1]
      cases z.solved.witness <;> simp [firstWitness]

def memoRecursive (strong : Bool) : Nat → Nat → ClauseTree → MemoMeasured
  | 0,n,t => memoEnumLeaf n t.flatten
  | _+1,n,.empty => memoEnumLeaf n []
  | _+1,n,.leaf c => memoEnumLeaf n [c]
  | fuel+1,n,.node l r =>
    match fiberPlan n l.flatten r.flatten with
    | none => memoEnumLeaf n (l.flatten++r.flatten)
    | some p =>
      (memoFibers strong p l r (memoRecursive strong fuel p.freeCount)
        (words (pivotCount p)) []).1

theorem memo_recursive_correct (strong : Bool) (fuel : Nat) {n : Nat} {t : ClauseTree}
    (hf : FormBounded n t.flatten) :
    (memoRecursive strong fuel n t).solved.Correct n [] t.flatten := by
  induction fuel generalizing n t with
  | zero => exact memo_enum_leaf_correct hf
  | succ fuel ih =>
    cases t with
    | empty => exact memo_enum_leaf_correct hf
    | leaf c => exact memo_enum_leaf_correct hf
    | node l r =>
      have hl := bounded_left hf
      have hr := bounded_right hf
      simp only [memoRecursive]
      cases ep : fiberPlan n l.flatten r.flatten with
      | none => exact memo_enum_leaf_correct hf
      | some p =>
        obtain ⟨hp,width,_,_⟩ := fiber_plan_info hl hr ep
        have h := memo_fibers_info hl hr ep strong (memoRecursive strong fuel p.freeCount)
          (fun t ht => ih ht) (words (pivotCount p))
          (fun _ hw => ParityProjection.word_length hw) [] (by intro e he; contradiction)
        refine ⟨h.1.trans (fiber_sum_count hp width hf),?_,h.2.2.1⟩
        intro a e
        obtain ⟨len,yes,_⟩ := h.2.1 a e
        exact ⟨len,rfl,yes⟩

end PvsNP.CNF.Affine.Fourier
