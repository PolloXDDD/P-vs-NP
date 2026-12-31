import PvsNP.AffineFourierFiberBudget

/-! Preserve the clause-tree shape when translating a fiber.
Recursive conditional decomposition may use arbitrary verified
subsolvers, including a depth-limited exact fallback. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def mapClauseTree (k : FormLiteral → FormLiteral) : ClauseTree → ClauseTree
  | .empty => .empty
  | .leaf c => .leaf (c.map k)
  | .node l r => .node (mapClauseTree k l) (mapClauseTree k r)

theorem map_tree_flatten (k : FormLiteral → FormLiteral) (t : ClauseTree) :
    (mapClauseTree k t).flatten=t.flatten.map (List.map k) := by
  induction t with
  | empty => rfl
  | leaf c => rfl
  | node l r il ir => simp [mapClauseTree,ClauseTree.flatten,il,ir]

theorem map_tree_nodes (k : FormLiteral → FormLiteral) (t : ClauseTree) :
    (mapClauseTree k t).nodes=t.nodes := by
  induction t with
  | empty => rfl
  | leaf c => rfl
  | node l r il ir => simp [mapClauseTree,ClauseTree.nodes,il,ir]

def fiberTree (p : Plan) (w : Bits) (t : ClauseTree) : ClauseTree :=
  mapClauseTree (fun l => pullLiteral (fiberDirection p) (shiftLiteral (representative p w) l)) t

theorem fiber_tree_flatten (p : Plan) (w : Bits) (t : ClauseTree) :
    (fiberTree p w t).flatten=fiberFormula p w t.flatten := by
  simp [fiberTree,map_tree_flatten,fiberFormula,pullFormula,shiftFormula,List.map_map,Function.comp_def]

theorem fiber_tree_nodes (p : Plan) (w : Bits) (t : ClauseTree) :
    (fiberTree p w t).nodes=t.nodes := map_tree_nodes _ t

def fiberCombine (p : Plan) (w : Bits) (f g : FormCNF) (x y : Solved) : Solved :=
  let z := combineIndependent p.freeCount (fiberFormula p w f) (fiberFormula p w g) x y
  ⟨z.count,z.witness.map (decodePair p w)⟩

theorem fiber_combine_correct {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p)
    {w : Bits} (wl : w.length=pivotCount p) {x y : Solved}
    (hx : x.Correct p.freeCount [] (fiberFormula p w f))
    (hy : y.Correct p.freeCount [] (fiberFormula p w g)) :
    FiberCorrect n p w (f++g) (fiberCombine p w f g x y) := by
  obtain ⟨hp,width,_,_⟩ := fiber_plan_info hf hg ep
  let a := fiberFormula p w f
  let b := fiberFormula p w g
  let z := combineIndependent p.freeCount a b x y
  have hz : z.Correct p.freeCount [] (a++b) :=
    combine_independent_correct (fiber_formula_bounded hp w f) (fiber_formula_bounded hp w g)
      (fiber_condition_independent hf hg ep w) hx hy
  change FiberCorrect n p w (f++g) ⟨z.count,z.witness.map (decodePair p w)⟩
  refine ⟨?_,?_,?_⟩
  · rw [fiber_formula_append]
    exact hz.1
  · intro u eu
    change z.witness.map (decodePair p w)=some u at eu
    cases ev : z.witness with
    | none => simp [ev] at eu
    | some v =>
      simp only [ev,Option.map_some,Option.some.injEq] at eu
      subst u
      obtain ⟨vl,_,ok⟩ := hz.2.1 v ev
      refine ⟨(decoded_length p w v).trans width,?_,decode_pair_pivot p wl vl⟩
      rw [←fiber_formula_eval p w v (f++g) vl,fiber_formula_append]
      exact ok
  · change z.witness.map (decodePair p w)=none ↔ z.count=0
    cases e : z.witness with
    | none => simpa [e] using hz.2.2
    | some v => simpa [e] using hz.2.2

def aggregateFibers (k : Bits → Solved) : List Bits → Solved
  | [] => Solved.no
  | w::ws => addFiber (k w) (aggregateFibers k ws)

theorem aggregate_fibers_correct {n : Nat} {p : Plan} {f : FormCNF}
    (k : Bits → Solved) (ws : List Bits)
    (hk : ∀ w∈ws,FiberCorrect n p w f (k w)) :
    (aggregateFibers k ws).count=fiberCountList p f ws ∧
    (∀ a,(aggregateFibers k ws).witness=some a →
      a.length=n ∧ testForms f a=true ∧ quotientSeed p a∈ws) ∧
    ((aggregateFibers k ws).witness=none ↔ (aggregateFibers k ws).count=0) := by
  induction ws with
  | nil => exact ⟨rfl,by intro a h; contradiction,by simp [aggregateFibers,Solved.no]⟩
  | cons w ws ih =>
    have h := hk w (by simp)
    obtain ⟨cnt,win,hn⟩ := ih (fun v hv => hk v (by simp [hv]))
    refine ⟨?_,?_,?_⟩
    · change (k w).count+(aggregateFibers k ws).count=_
      rw [h.1,cnt]
      rfl
    · intro a e
      change firstWitness (k w).witness (aggregateFibers k ws).witness=some a at e
      cases z : (k w).witness with
      | none =>
        rw [z] at e
        obtain ⟨len,yes,mem⟩ := win a e
        exact ⟨len,yes,List.mem_cons_of_mem _ mem⟩
      | some v =>
        rw [z] at e
        change some v=some a at e
        cases e
        obtain ⟨len,yes,seed⟩ := h.2.1 a z
        exact ⟨len,yes,by rw [seed]; exact List.mem_cons_self⟩
    · change firstWitness (k w).witness (aggregateFibers k ws).witness=none ↔
        (k w).count+(aggregateFibers k ws).count=0
      rw [Nat.add_eq_zero_iff,←h.2.2,←hn]
      cases (k w).witness <;> simp [firstWitness]

/-- The fuel bounds decomposition depth, not correctness. Recursing
under a fiber changes the child labels but preserves its shape. -/
def recursiveFiberSolve (triple : Bool) : Nat → Nat → ClauseTree → Solved
  | 0,n,t => solveFiberSide triple n t.flatten
  | _+1,n,.empty => solveFiberSide triple n []
  | _+1,n,.leaf c => solveFiberSide triple n [c]
  | fuel+1,n,.node l r =>
    match fiberPlan n l.flatten r.flatten with
    | none => solveFiberSide triple n (l.flatten++r.flatten)
    | some p =>
      aggregateFibers (fun w => fiberCombine p w l.flatten r.flatten
        (recursiveFiberSolve triple fuel p.freeCount (fiberTree p w l))
        (recursiveFiberSolve triple fuel p.freeCount (fiberTree p w r)))
        (words (pivotCount p))

theorem recursive_fiber_correct (triple : Bool) (fuel : Nat) {n : Nat} {t : ClauseTree}
    (hf : FormBounded n t.flatten) :
    (recursiveFiberSolve triple fuel n t).Correct n [] t.flatten := by
  induction fuel generalizing n t with
  | zero => exact solve_fiber_side_correct hf triple
  | succ fuel ih =>
    cases t with
    | empty => exact solve_fiber_side_correct hf triple
    | leaf c => exact solve_fiber_side_correct hf triple
    | node l r =>
      have hl := bounded_left hf
      have hr := bounded_right hf
      simp only [recursiveFiberSolve]
      cases ep : fiberPlan n l.flatten r.flatten with
      | none => exact solve_fiber_side_correct hf triple
      | some p =>
        obtain ⟨hp,width,_,_⟩ := fiber_plan_info hl hr ep
        obtain ⟨cnt,win,no⟩ := aggregate_fibers_correct
          (n:=n) (p:=p) (f:=l.flatten++r.flatten)
          (fun w => fiberCombine p w l.flatten r.flatten
            (recursiveFiberSolve triple fuel p.freeCount (fiberTree p w l))
            (recursiveFiberSolve triple fuel p.freeCount (fiberTree p w r)))
          (words (pivotCount p)) (by
            intro w hw
            have h1 : FormBounded p.freeCount (fiberTree p w l).flatten := by
              rw [fiber_tree_flatten]; exact fiber_formula_bounded hp w _
            have h2 : FormBounded p.freeCount (fiberTree p w r).flatten := by
              rw [fiber_tree_flatten]; exact fiber_formula_bounded hp w _
            have x := ih h1
            have y := ih h2
            rw [fiber_tree_flatten] at x y
            exact fiber_combine_correct hl hr ep (ParityProjection.word_length hw) x y)
        refine ⟨cnt.trans (fiber_sum_count hp width hf),?_,no⟩
        intro a e
        obtain ⟨len,yes,_⟩ := win a e
        exact ⟨len,rfl,yes⟩

end PvsNP.CNF.Affine.Fourier
