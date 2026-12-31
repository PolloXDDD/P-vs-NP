import PvsNP.AffineFourierFiberKernel

/-! Pulling both formulas back to the direction space of a common
frequency fiber removes exactly the shared rank. The remaining
homogeneous observable spaces have zero intersection rank. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem homogeneous_pull_model {n : Nat} {h : Space} (hh : h.Valid n)
    (zh : Model h.basis (List.replicate n false)) (f : FormCNF) (w : Bits) :
    Model (homogeneous (pullFormula h f)) w ↔ Model (homogeneous f) (h.key.run w) := by
  have ev : ∀ l : FormLiteral,dot (pullLiteral h l).1.1 w=dot l.1.1 (h.key.run w) := by
    intro l
    have q := row_form_eval h l.1 w
    change dot (rowForm h l.1).1 w=_
    simpa [evalForm,homogeneous_row_offset hh zh l.1] using q
  constructor
  · intro m r hr
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    have mr : ((pullLiteral h l).1.1,false)∈homogeneous (pullFormula h f) :=
      List.mem_flatMap.mpr ⟨c.map (pullLiteral h),List.mem_map.mpr ⟨c,hc,rfl⟩,
        List.mem_map.mpr ⟨pullLiteral h l,List.mem_map.mpr ⟨l,hl,rfl⟩,rfl⟩⟩
    have q := m _ mr
    change dot (pullLiteral h l).1.1 w=false at q
    rw [ev l] at q
    exact q
  · intro m r hr
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
    have q := m (l.1.1,false) (List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)
    change dot (pullLiteral h l).1.1 w=false
    rw [ev l]
    exact q

theorem pull_kernel_nullity {n : Nat} {h p : Space} {f : FormCNF}
    (hh : h.Valid n) (zh : Model h.basis (List.replicate n false))
    (hp : p.Valid n) (ep : Equiv n p.basis (homogeneous f))
    (sub : Included n p h) :
    nullity h.key.free (suffixKernel h.key.free (pullFormula h f))=p.key.free := by
  obtain ⟨t,et,ht,dim,_⟩ := relative_space_dimension hh hp sub
  obtain ⟨u,eu,hu,equ⟩ := suffix_exists (pull_formula_bounded hh f)
  have eq : Equiv h.key.free u.basis t.basis := by
    intro w wl
    rw [equ w wl,homogeneous_pull_model hh zh]
    have len := (key_run_model hh w wl).1
    rw [←ep _ len,←system_test_exact]
    have e := relative_space_test (s:=p) hh wl
    rw [et] at e
    change systemTest t.basis w=systemTest p.basis (h.key.run w) at e
    rw [←e,system_test_exact]
  have e := (canonical_iff hu.1 ht.1).mpr eq
  rw [hu.2,ht.2] at e
  have k := Option.some.inj e
  simp [nullity,eu,k,dim]

theorem pull_append (h : Space) (f g : FormCNF) :
    pullFormula h (f++g)=pullFormula h f++pullFormula h g := by simp [pullFormula]

theorem fiber_rank_zero {n : Nat} {p q b h t : Space} {f g : FormCNF}
    (hp : p.Valid n) (hq : q.Valid n) (hb : b.Valid n) (hh : h.Valid n) (ht : t.Valid n)
    (ep : Equiv n p.basis (homogeneous f)) (eq : Equiv n q.basis (homogeneous g))
    (eb : Equiv n b.basis (boundaryRows p q)) (eh : Equiv n h.basis (dualRows b))
    (et : Equiv n t.basis (homogeneous (f++g))) :
    cutRank h.key.free [] (pullFormula h f) (pullFormula h g)=0 := by
  have zb := (eb _ (by simp)).mpr (common_zero n p q)
  have zh := (eh _ (by simp)).mpr (dual_zero n b)
  have zp := (ep _ (by simp)).mpr (prefix_zero n [] f)
  have zq := (eq _ (by simp)).mpr (prefix_zero n [] g)
  have joint : Equiv n t.basis (p.basis++q.basis) := by
    intro a len
    rw [et a len,homogeneous_append,model_append,model_append,ep a len,eq a len]
  have d1 := dual_dimension hb hh zb eh
  have d2 := boundary_dimension_identity hp hq hb ht zp zq eb joint
  obtain ⟨sp,sq⟩ := common_kernel_included hp hq hb eb eh
  have st : Included n t h := fun a len m => sp a len ((model_append.mp ((joint a len).mp m)).1)
  have pf := pull_kernel_nullity hh zh hp ep sp
  have pg := pull_kernel_nullity hh zh hq eq sq
  have pt := pull_kernel_nullity hh zh ht et st
  rw [pull_append] at pt
  rw [←primal_cut_rank (rs:=[]) (by intro r hr; contradiction)
    (pull_formula_bounded hh f) (pull_formula_bounded hh g)]
  change h.key.free+nullity h.key.free (suffixKernel h.key.free (pullFormula h f++pullFormula h g))-
    (nullity h.key.free (suffixKernel h.key.free (pullFormula h f))+
      nullity h.key.free (suffixKernel h.key.free (pullFormula h g)))=0
  rw [pf,pg,pt]
  omega

theorem cut_direction_rank_zero {n : Nat} {f g : FormCNF} {b h : Space}
    (hf : FormBounded n f) (hg : FormBounded n g)
    (eb : cutBoundary n [] f g=some b) (eh : dualSpace n b=some h) :
    h.Valid n ∧ h.key.free+cutRank n [] f g=n ∧
      cutRank h.key.free [] (pullFormula h f) (pullFormula h g)=0 := by
  obtain ⟨p,ep,hp,eqp⟩ := suffix_exists hf
  obtain ⟨q,eq,hq,eqq⟩ := suffix_exists hg
  obtain ⟨t,et,ht,eqt⟩ := suffix_exists (bounded_cat hf hg)
  have e : boundarySpace n p q=some b := by
    have same : prefixKernel n [] f=suffixKernel n f := rfl
    simpa [cutBoundary,same,ep,eq] using eb
  obtain ⟨hb,eqb,_⟩ := normalize_space_valid
    (bounded_append (dual_rows_bounded hp) (dual_rows_bounded hq)) e
  obtain ⟨hh,eqh,_⟩ := normalize_space_valid (dual_rows_bounded hb) eh
  refine ⟨hh,?_,fiber_rank_zero hp hq hb hh ht eqp eqq eqb eqh eqt⟩
  have z := (eqb _ (by simp)).mpr (common_zero n p q)
  have d := dual_dimension hb hh z eqh
  simpa [cutRank,eb] using d

end PvsNP.CNF.Affine.Fourier
