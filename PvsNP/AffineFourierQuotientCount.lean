import PvsNP.AffineFourierQuotientCube

/-! Invisible homogeneous directions are free multiplicities, not
extra constraints. Solve on pivot coordinates and multiply the
exact count by two to the dimension of the kernel. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

theorem quotient_decoded {n : Nat} {p : Plan} {f : FormCNF}
    (hf : FormBounded n f) (ep : buildPlan n (homogeneous f)=some p) (w v : Bits) :
    testForms f (decodePair p w v)=testForms (quotientFormula p f) w := by
  have hk := (plan_sound (homogeneous_bounded hf) ep).2 v
  rw [decodePair,kernel_test_invariant hk,quotient_test]

theorem quotient_rep_test {n : Nat} {p : Plan} {f : FormCNF}
    (hf : FormBounded n f) (ep : buildPlan n (homogeneous f)=some p)
    {a : Bits} (ha : a.length=n) :
    testForms (quotientFormula p f) (quotientSeed p a)=testForms f a := by
  have h := quotient_decoded hf ep (quotientSeed p a) (freeSeed p a)
  rw [decode_pair_inverse p (ha.trans (plan_sound (homogeneous_bounded hf) ep).1.symm)] at h
  exact h.symm

theorem pair_cube_count {n : Nat} {p : Plan} {f : FormCNF}
    (hf : FormBounded n f) (ep : buildPlan n (homogeneous f)=some p) (ws : List Bits) :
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
      exact quotient_decoded hf ep w v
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

theorem quotient_count {n : Nat} {p : Plan} {f : FormCNF}
    (hf : FormBounded n f) (ep : buildPlan n (homogeneous f)=some p) :
    countForms n [] f=2^p.freeCount*countForms (pivotCount p) [] (quotientFormula p f) := by
  rw [count_forms_exact (by intro r h; contradiction) hf,
    count_forms_exact (by intro r h; contradiction) (quotient_bound p f)]
  have w := (plan_sound (homogeneous_bounded hf) ep).1
  have perm := (pair_cube_perm p).filter (testForms f)
  rw [w] at perm
  have eq := perm.length_eq
  rw [pair_cube_count hf ep] at eq
  simpa [accepted,systemTest] using eq.symm

theorem quotient_plan_exists {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    ∃ p,buildPlan n (homogeneous f)=some p := by
  have h : Model (homogeneous f) (List.replicate n false) := by
    intro r hr
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    exact dot_right_zero _ _
  obtain ⟨p,w,e,_,_⟩ := plan_complete (homogeneous_bounded hf) (by simp) h
  exact ⟨p,e⟩

def quotientSolve (triple : Bool) (n : Nat) (f : FormCNF) : Solved :=
  match buildPlan n (homogeneous f) with
  | none => Solved.no
  | some p =>
    let z := semanticSolve triple (pivotCount p) [] (quotientFormula p f)
    ⟨2^p.freeCount*z.count,z.witness.map (representative p)⟩

theorem quotient_solve_correct {n : Nat} {f : FormCNF} (hf : FormBounded n f) (triple : Bool) :
    (quotientSolve triple n f).Correct n [] f := by
  unfold quotientSolve
  obtain ⟨p,ep⟩ := quotient_plan_exists hf
  rw [ep]
  let z := semanticSolve triple (pivotCount p) [] (quotientFormula p f)
  have h := semantic_solve_correct (rs:=[]) (by intro r hr; contradiction) (quotient_bound p f) triple
  change (⟨2^p.freeCount*z.count,z.witness.map (representative p)⟩ : Solved).Correct n [] f
  refine ⟨?_,?_,?_⟩
  · change 2^p.freeCount*z.count=countForms n [] f
    rw [quotient_count hf ep,h.1]
  · intro a ha
    change z.witness.map (representative p)=some a at ha
    cases e : z.witness with
    | none => simp [e] at ha
    | some w =>
      simp only [e,Option.map_some,Option.some.injEq] at ha
      subst a
      obtain ⟨len,_,yes⟩ := h.2.1 w e
      exact ⟨(representative_length p w).trans (plan_sound (homogeneous_bounded hf) ep).1,
        rfl,(quotient_test p f w) ▸ yes⟩
  · change z.witness.map (representative p)=none ↔ 2^p.freeCount*z.count=0
    have pos : 2^p.freeCount≠0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    have hh : z.witness=none ↔ z.count=0 := h.2.2
    cases e : z.witness with
    | none => simpa [e,Nat.mul_eq_zero,pos] using hh
    | some w => simpa [e,Nat.mul_eq_zero,pos] using hh

def quotientRestrictedSolve (triple : Bool) (n : Nat) (rs : System) (f : FormCNF) : Solved :=
  match unitRebase n rs f with
  | none => Solved.no
  | some r => (quotientSolve triple r.base.key.free r.formula).lift r.base

theorem quotient_restricted_solve_correct {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (triple : Bool) :
    (quotientRestrictedSolve triple n rs f).Correct n rs f := by
  unfold quotientRestrictedSolve
  cases e : unitRebase n rs f with
  | none =>
    have eb : unitBase n rs f=none := by
      unfold unitRebase at e
      cases h : unitBase n rs f
      · rfl
      · simp [h] at e
    exact no_correct hr hf (fun a len => unit_base_none hr hf eb len)
  | some r =>
    obtain ⟨hv,pred,_⟩ := unit_rebase_info hr hf e
    exact lift_correct (quotient_solve_correct hv.2 triple) (unit_rebase_count hr hf e) hv pred

end PvsNP.CNF.Affine.Fourier
