import PvsNP.AffineFourierFiberRank

/-! Enumerate only the interface coordinates. For each representative,
translate the two formulas and pull them into the same direction
space. Their conditional cut always has rank zero. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def shiftLiteral (a : Bits) (l : FormLiteral) : FormLiteral :=
  ((l.1.1,Bool.xor l.1.2 (dot l.1.1 a)),l.2)

def shiftFormula (a : Bits) (f : FormCNF) : FormCNF :=
  f.map fun c => c.map (shiftLiteral a)

theorem shift_literal_eval (a w : Bits) (l : FormLiteral) :
    evalForm (shiftLiteral a l).1 w=evalForm l.1 (addBits a w) := by
  change Bool.xor (Bool.xor l.1.2 (dot l.1.1 a)) (dot l.1.1 w)=
    Bool.xor l.1.2 (dot l.1.1 (addBits a w))
  rw [dot_symm l.1.1 (addBits a w),dot_add,dot_symm a l.1.1,dot_symm w l.1.1]
  cases l.1.2 <;> cases dot l.1.1 a <;> cases dot l.1.1 w <;> rfl

theorem shift_formula_eval (a w : Bits) (f : FormCNF) :
    testForms (shiftFormula a f) w=testForms f (addBits a w) := by
  have e : ∀ l : FormLiteral,(shiftLiteral a l).2=l.2 := fun _ => rfl
  simp [shiftFormula,testForms,List.all_map,List.any_map,Function.comp_def,shift_literal_eval,e]

theorem shift_homogeneous (a : Bits) (f : FormCNF) :
    homogeneous (shiftFormula a f)=homogeneous f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change (c.map (shiftLiteral a)).map (fun l => (l.1.1,false))++homogeneous (shiftFormula a f)=
      c.map (fun l => (l.1.1,false))++homogeneous f
    rw [ih,List.map_map]
    rfl

theorem pull_shift_homogeneous (h : Space) (a : Bits) (f : FormCNF) :
    homogeneous (pullFormula h (shiftFormula a f))=homogeneous (pullFormula h f) := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change ((c.map (shiftLiteral a)).map (pullLiteral h)).map (fun l => (l.1.1,false))++
        homogeneous (pullFormula h (shiftFormula a f))=
      (c.map (pullLiteral h)).map (fun l => (l.1.1,false))++homogeneous (pullFormula h f)
    rw [ih,List.map_map,List.map_map,List.map_map]
    rfl

theorem rank_homogeneous_congr (n : Nat) {f g f' g' : FormCNF}
    (e : homogeneous f=homogeneous f') (d : homogeneous g=homogeneous g') :
    cutRank n [] f g=cutRank n [] f' g' := by
  simp [cutRank,cutBoundary,prefixKernel,prefixRows,suffixKernel,e,d]

def fiberDirection (p : Plan) : Space := ⟨signature p,p.basis⟩

def fiberPlan (n : Nat) (f g : FormCNF) : Option Plan := do
  let b ← cutBoundary n [] f g
  buildPlan n (dualRows b)

theorem fiber_plan_exists {n : Nat} {f g : FormCNF} (hf : FormBounded n f) (hg : FormBounded n g) :
    ∃ p,fiberPlan n f g=some p := by
  obtain ⟨s,es,hs,_⟩ := suffix_exists hf
  obtain ⟨t,et,ht,_⟩ := suffix_exists hg
  obtain ⟨b,eb,hb,_⟩ := boundary_exists hs ht
  obtain ⟨p,w,ep,_,_⟩ := plan_complete (dual_rows_bounded hb)
    (by simp : (List.replicate n false).length=n) (dual_zero n b)
  have same : prefixKernel n [] f=suffixKernel n f := rfl
  exact ⟨p,by simp [fiberPlan,cutBoundary,same,es,et,eb,ep]⟩

theorem fiber_plan_info {n : Nat} {f g : FormCNF} {p : Plan}
    (hf : FormBounded n f) (hg : FormBounded n g) (e : fiberPlan n f g=some p) :
    (fiberDirection p).Valid n ∧ p.width=n ∧ pivotCount p=cutRank n [] f g ∧
      cutRank p.freeCount [] (pullFormula (fiberDirection p) f) (pullFormula (fiberDirection p) g)=0 := by
  unfold fiberPlan at e
  cases eb : cutBoundary n [] f g with
  | none => simp [eb] at e
  | some b =>
    have ep : buildPlan n (dualRows b)=some p := by simpa [eb] using e
    have eh : dualSpace n b=some (fiberDirection p) := by simp [dualSpace,normalizeSpace,ep,fiberDirection]
    obtain ⟨hv,dim,zero⟩ := cut_direction_rank_zero hf hg eb eh
    have width := (pivot_free_width p)
    have de : (fiberDirection p).key.free=p.freeCount := rfl
    rw [de] at dim zero
    have len : p.width=n := by
      obtain ⟨s,es,hs,_⟩ := suffix_exists hf
      obtain ⟨t,et,ht,_⟩ := suffix_exists hg
      have eq : boundarySpace n s t=some b := by
        have same : prefixKernel n [] f=suffixKernel n f := rfl
        simpa [cutBoundary,same,es,et] using eb
      have hb := (normalize_space_valid (bounded_append (dual_rows_bounded hs) (dual_rows_bounded ht)) eq).1
      exact (plan_sound (dual_rows_bounded hb) ep).1
    exact ⟨hv,len,by omega,zero⟩

def fiberFormula (p : Plan) (w : Bits) (f : FormCNF) : FormCNF :=
  pullFormula (fiberDirection p) (shiftFormula (representative p w) f)

theorem fiber_formula_eval (p : Plan) (w v : Bits) (f : FormCNF)
    (vl : v.length=p.freeCount) :
    testForms (fiberFormula p w f) v=testForms f (decodePair p w v) := by
  rw [fiberFormula,pull_formula_exact,shift_formula_eval]
  change testForms f (addBits (representative p w) ((signature p).run v))=_
  rw [signature_run p v vl]
  rfl

theorem fiber_formula_bounded {n : Nat} {p : Plan} (hp : (fiberDirection p).Valid n)
    (w : Bits) (f : FormCNF) : FormBounded p.freeCount (fiberFormula p w f) :=
  pull_formula_bounded hp _

theorem fiber_formula_append (p : Plan) (w : Bits) (f g : FormCNF) :
    fiberFormula p w (f++g)=fiberFormula p w f++fiberFormula p w g := by
  simp [fiberFormula,pullFormula,shiftFormula,List.map_append]

theorem fiber_condition_independent {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p)
    (w : Bits) :
    cutRank p.freeCount [] (fiberFormula p w f) (fiberFormula p w g)=0 := by
  obtain ⟨_,_,_,rank⟩ := fiber_plan_info hf hg ep
  exact (rank_homogeneous_congr _ (pull_shift_homogeneous _ _ _) (pull_shift_homogeneous _ _ _)).trans rank

end PvsNP.CNF.Affine.Fourier
