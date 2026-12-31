import PvsNP.AffineFourierPeriods

/-! Exact semantic quotient with the original predicate evaluated
on canonical representatives, even when individual literals are
not invariant under the full semantic period space. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

theorem semantic_decoded {n : Nat} {p : Plan} {f : FormCNF}
    (hf : FormBounded n f) (ep : buildPlan n (semanticRows n f)=some p) (w v : Bits) :
    testForms f (decodePair p w v)=testForms (quotientFormula p f) w := by
  have h := plan_sound (semantic_rows_bounded hf) ep
  have period := (semantic_period_iff hf ((p.run_length v).trans h.1)).mpr (h.2 v)
  rw [decodePair,period.2 _ ((representative_length p w).trans h.1),quotient_test]

theorem semantic_pair_cube_count {n : Nat} {p : Plan} {f : FormCNF}
    (hf : FormBounded n f) (ep : buildPlan n (semanticRows n f)=some p) (ws : List Bits) :
    ((pairCube p ws).filter (testForms f)).length=
      2^p.freeCount*(ws.filter (testForms (quotientFormula p f))).length := by
  induction ws with
  | nil => simp [pairCube]
  | cons w ws ih =>
    change (((words p.freeCount).map (decodePair p w)++pairCube p ws).filter _).length=_
    rw [List.filter_append,List.length_append,ih,List.filter_map,List.length_map]
    have eq : (fun v => testForms f (decodePair p w v))=
        (fun _ => testForms (quotientFormula p f) w) := by
      funext v
      exact semantic_decoded hf ep w v
    change ((words p.freeCount).filter (fun v => testForms f (decodePair p w v))).length+_ = _
    rw [eq]
    cases e : testForms (quotientFormula p f) w with
    | false => simp [e]
    | true =>
      simp only [e,List.filter_cons]
      change ((words p.freeCount).filter (fun _ => true)).length+2^p.freeCount*(ws.filter (testForms (quotientFormula p f))).length=2^p.freeCount*((ws.filter (testForms (quotientFormula p f))).length+1)
      have h : ((words p.freeCount).filter (fun _ => true)).length=2^p.freeCount := by
        rw [List.filter_eq_self.mpr (by intro x hx; rfl),ParityProjection.words_length]
      rw [h,Nat.mul_add,Nat.mul_one]
      omega

theorem semantic_quotient_count {n : Nat} {p : Plan} {f : FormCNF}
    (hf : FormBounded n f) (ep : buildPlan n (semanticRows n f)=some p) :
    countForms n [] f=2^p.freeCount*countForms (pivotCount p) [] (quotientFormula p f) := by
  rw [count_forms_exact (by intro r h; contradiction) hf,
    count_forms_exact (by intro r h; contradiction) (quotient_bound p f)]
  have w := (plan_sound (semantic_rows_bounded hf) ep).1
  have perm := (pair_cube_perm p).filter (testForms f)
  rw [w] at perm
  have eq := perm.length_eq
  rw [semantic_pair_cube_count hf ep] at eq
  simpa [accepted,systemTest] using eq.symm

def semanticQuotientSolve (triple : Bool) (n : Nat) (f : FormCNF) : Solved :=
  match buildPlan n (semanticRows n f) with
  | none => Solved.no
  | some p =>
    let z := semanticSolve triple (pivotCount p) [] (quotientFormula p f)
    ⟨2^p.freeCount*z.count,z.witness.map (representative p)⟩

theorem semantic_quotient_solve_correct {n : Nat} {f : FormCNF} (hf : FormBounded n f) (triple : Bool) :
    (semanticQuotientSolve triple n f).Correct n [] f := by
  unfold semanticQuotientSolve
  obtain ⟨p,ep⟩ := semantic_plan_exists hf
  rw [ep]
  let z := semanticSolve triple (pivotCount p) [] (quotientFormula p f)
  have h := semantic_solve_correct (rs:=[]) (by intro r hr; contradiction) (quotient_bound p f) triple
  change (⟨2^p.freeCount*z.count,z.witness.map (representative p)⟩ : Solved).Correct n [] f
  refine ⟨?_,?_,?_⟩
  · change 2^p.freeCount*z.count=countForms n [] f
    rw [semantic_quotient_count hf ep,h.1]
  · intro a ha
    change z.witness.map (representative p)=some a at ha
    cases e : z.witness with
    | none => simp [e] at ha
    | some w =>
      simp only [e,Option.map_some,Option.some.injEq] at ha
      subst a
      obtain ⟨len,_,yes⟩ := h.2.1 w e
      exact ⟨(representative_length p w).trans (plan_sound (semantic_rows_bounded hf) ep).1,
        rfl,(quotient_test p f w) ▸ yes⟩
  · change z.witness.map (representative p)=none ↔ 2^p.freeCount*z.count=0
    have pos : 2^p.freeCount≠0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    have hh : z.witness=none ↔ z.count=0 := h.2.2
    cases e : z.witness with
    | none => simpa [e,Nat.mul_eq_zero,pos] using hh
    | some w => simpa [e,Nat.mul_eq_zero,pos] using hh

end PvsNP.CNF.Affine.Fourier
