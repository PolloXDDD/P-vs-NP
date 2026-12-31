import PvsNP.AffineFourierFiberPlan

/-! Count each conditional fiber independently and add the results.
The cube bijection ensures each full assignment is counted exactly
once. The executable enumerates only the interface words. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def fiberCountList (p : Plan) (f : FormCNF) (ws : List Bits) : Nat :=
  (ws.map fun w => countForms p.freeCount [] (fiberFormula p w f)).sum

theorem pair_cube_fiber_count {n : Nat} {p : Plan} {f : FormCNF}
    (hp : (fiberDirection p).Valid n) (ws : List Bits) :
    ((pairCube p ws).filter (testForms f)).length=fiberCountList p f ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (((words p.freeCount).map (decodePair p w)++pairCube p ws).filter _).length=_
    rw [List.filter_append,List.length_append,ih,List.filter_map,List.length_map]
    have eq : ((words p.freeCount).filter (fun v => testForms f (decodePair p w v)))=
        (words p.freeCount).filter (testForms (fiberFormula p w f)) := by
      apply List.filter_congr
      intro v hv
      exact (fiber_formula_eval p w v f (ParityProjection.word_length hv)).symm
    change ((words p.freeCount).filter (fun v => testForms f (decodePair p w v))).length+_ = _
    rw [eq]
    have e := count_forms_exact (rs:=[]) (by intro r h; contradiction) (fiber_formula_bounded hp w f)
    change countForms p.freeCount [] (fiberFormula p w f)=_ at e
    have e' : countForms p.freeCount [] (fiberFormula p w f)=
        ((words p.freeCount).filter (testForms (fiberFormula p w f))).length := by
      simpa [accepted,systemTest] using e
    rw [←e']
    rfl

theorem fiber_sum_count {n : Nat} {p : Plan} {f : FormCNF}
    (hp : (fiberDirection p).Valid n) (width : p.width=n) (hf : FormBounded n f) :
    fiberCountList p f (words (pivotCount p))=countForms n [] f := by
  have eq := ((pair_cube_perm p).filter (testForms f)).length_eq
  rw [pair_cube_fiber_count hp,width] at eq
  rw [count_forms_exact (by intro r h; contradiction) hf]
  simpa [accepted,systemTest] using eq

theorem fiber_count_product {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p)
    (w : Bits) :
    2^p.freeCount*countForms p.freeCount [] (fiberFormula p w (f++g))=
      countForms p.freeCount [] (fiberFormula p w f)*
      countForms p.freeCount [] (fiberFormula p w g) := by
  obtain ⟨hp,_,_,_⟩ := fiber_plan_info hf hg ep
  rw [fiber_formula_append]
  exact independent_count_product (fiber_formula_bounded hp w f)
    (fiber_formula_bounded hp w g) (fiber_condition_independent hf hg ep w)

/-- Fold the newly fixed interface literals before collecting unit
equations or constructing a quotient of the side. -/
def solveFiberSide (triple : Bool) (n : Nat) (f : FormCNF) : Solved :=
  quotientRestrictedSolve triple n [] (foldFormula f)

theorem solve_fiber_side_correct {n : Nat} {f : FormCNF}
    (hf : FormBounded n f) (triple : Bool) : (solveFiberSide triple n f).Correct n [] f := by
  have h := quotient_restricted_solve_correct (rs:=[]) (by intro r hr; contradiction)
    (fold_formula_bounded hf) triple
  have eq : countForms n [] (foldFormula f)=countForms n [] f := by
    rw [count_forms_exact (by intro r hr; contradiction) (fold_formula_bounded hf),
      count_forms_exact (by intro r hr; contradiction) hf]
    apply congrArg List.length
    apply List.filter_congr
    intro a ha
    simp [fold_formula_exact]
  refine ⟨h.1.trans eq,?_,h.2.2⟩
  intro a e
  obtain ⟨len,rs,ok⟩ := h.2.1 a e
  exact ⟨len,rs,(fold_formula_exact f a) ▸ ok⟩

def fiberResult (triple : Bool) (p : Plan) (w : Bits) (f g : FormCNF) : Solved :=
  let a := fiberFormula p w f
  let b := fiberFormula p w g
  let x := solveFiberSide triple p.freeCount a
  let y := solveFiberSide triple p.freeCount b
  let z := combineIndependent p.freeCount a b x y
  ⟨z.count,z.witness.map (decodePair p w)⟩

def FiberCorrect (n : Nat) (p : Plan) (w : Bits) (f : FormCNF) (z : Solved) : Prop :=
  z.count=countForms p.freeCount [] (fiberFormula p w f) ∧
  (∀ a,z.witness=some a → a.length=n ∧ testForms f a=true ∧ quotientSeed p a=w) ∧
  (z.witness=none ↔ z.count=0)

theorem fiber_result_correct {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p)
    (triple : Bool) {w : Bits} (wl : w.length=pivotCount p) :
    FiberCorrect n p w (f++g) (fiberResult triple p w f g) := by
  obtain ⟨hp,width,_,_⟩ := fiber_plan_info hf hg ep
  let a := fiberFormula p w f
  let b := fiberFormula p w g
  let z := combineIndependent p.freeCount a b (solveFiberSide triple p.freeCount a)
    (solveFiberSide triple p.freeCount b)
  have ha := fiber_formula_bounded hp w f
  have hb := fiber_formula_bounded hp w g
  have hz : z.Correct p.freeCount [] (a++b) :=
    combine_independent_correct ha hb (fiber_condition_independent hf hg ep w)
      (solve_fiber_side_correct ha triple) (solve_fiber_side_correct hb triple)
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

end PvsNP.CNF.Affine.Fourier
