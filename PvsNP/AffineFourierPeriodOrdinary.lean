import PvsNP.AffineFourierPeriodSelectorBounds

/-! The single-instance construction is closed on coordinate
literals. Decode its output back to the repository's ordinary
CNF language, including its concrete unary-index input code. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def coordMask (i : Nat) : Bits := List.replicate i false++[true]
def CoordOnly (f : FormCNF) : Prop :=
  ∀ c∈f,∀ l∈c,∃ i : Nat,l.1.1=coordMask i

theorem coord_mask_length (i : Nat) : (coordMask i).length=i+1 := by simp [coordMask]

theorem coord_mask_dot (i : Nat) (a : Bits) :
    dot (coordMask i) a=ParityProjection.value a i := by
  induction i generalizing a with
  | zero =>
    cases a <;> simp [coordMask,dot,ParityProjection.value]
  | succ i ih =>
    cases a with
    | nil => simp [coordMask,List.replicate_succ,dot,ParityProjection.value]
    | cons b a =>
      change dot (false::coordMask i) (b::a)=ParityProjection.value (b::a) (i+1)
      simpa [dot,ParityProjection.value] using ih a

theorem coord_mask_find (i : Nat) : (coordMask i).findIdx id=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (false::coordMask i).findIdx id=i+1
    simp [List.findIdx_cons,ih]

def ordinaryLiteral (l : FormLiteral) : Literal :=
  ⟨l.1.1.findIdx id,Bool.xor l.2 l.1.2⟩

def ordinaryFormula (f : FormCNF) : Formula :=
  f.map (List.map ordinaryLiteral)

def liftOrdinary (f : Formula) : FormCNF :=
  f.map fun c => c.map fun l => ((coordMask l.index,false),l.positive)

theorem lift_ordinary_coordinate (f : Formula) : CoordOnly (liftOrdinary f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact ⟨u.index,rfl⟩

theorem lift_ordinary_bounded {n : Nat} {f : Formula} (hf : BooleanPolynomial.Bounded n f) :
    FormBounded n (liftOrdinary f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  rw [show (((coordMask u.index,false),u.positive) : FormLiteral).1.1.length=u.index+1 from coord_mask_length _]
  exact hf d hd u hu

theorem lift_ordinary_test (f : Formula) (a : Bits) :
    testForms (liftOrdinary f) a=BooleanPolynomial.formulaSat a f := by
  simp [liftOrdinary,testForms,List.all_map,List.any_map,Function.comp_def,evalForm,coord_mask_dot,
    BooleanPolynomial.formulaSat,ParityProjection.value]
  rfl

theorem ordinary_literal_exact {l : FormLiteral} {i : Nat} (h : l.1.1=coordMask i) (a : Bits) :
    BooleanPolynomial.litSat a (ordinaryLiteral l)=(evalForm l.1 a==l.2) := by
  simp only [ordinaryLiteral,BooleanPolynomial.litSat,h,coord_mask_find,evalForm,coord_mask_dot,ParityProjection.value]
  cases l.2 <;> cases l.1.2 <;> cases a[i]?.getD false <;> decide

theorem ordinary_formula_exact {f : FormCNF} (hf : CoordOnly f) (a : Bits) :
    BooleanPolynomial.formulaSat a (ordinaryFormula f)=testForms f a := by
  simp only [ordinaryFormula,BooleanPolynomial.formulaSat,BooleanPolynomial.clauseSat,testForms,
    List.all_map,List.any_map,Function.comp_def]
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro h <;> apply List.all_eq_true.mpr <;> intro c hc
  · obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
    obtain ⟨i,e⟩ := hf c hc l hl
    exact List.any_eq_true.mpr ⟨l,hl,by rwa [ordinary_literal_exact e] at yes⟩
  · obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
    obtain ⟨i,e⟩ := hf c hc l hl
    exact List.any_eq_true.mpr ⟨l,hl,by rwa [ordinary_literal_exact e]⟩

theorem ordinary_formula_bounded {n : Nat} {f : FormCNF} (hf : CoordOnly f) (hb : FormBounded n f) :
    BooleanPolynomial.Bounded n (ordinaryFormula f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  obtain ⟨i,e⟩ := hf d hd u hu
  have len := hb d hd u hu
  rw [e,coord_mask_length] at len
  change u.1.1.findIdx id<n
  rw [e,coord_mask_find]
  omega

theorem coord_append {f g : FormCNF} (hf : CoordOnly f) (hg : CoordOnly g) :
    CoordOnly (f++g) := by
  intro c hc l hl
  exact (List.mem_append.mp hc).elim (fun h => hf c h l hl) (fun h => hg c h l hl)

theorem coord_prefix_mask (m i : Nat) :
    List.replicate m false++coordMask i=coordMask (m+i) := by
  rw [coordMask,coordMask,←List.append_assoc,List.replicate_append_replicate]

theorem prefix_coordinate {f : FormCNF} (hf : CoordOnly f) (m : Nat) :
    CoordOnly (prefixFormula m f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  obtain ⟨i,e⟩ := hf d hd u hu
  exact ⟨m+i,by change List.replicate m false++u.1.1=coordMask (m+i); rw [e,coord_prefix_mask]⟩

theorem translate_coordinate {f : FormCNF} (hf : CoordOnly f) (k : Bits) :
    CoordOnly (translateFormula k f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact hf d hd u hu

theorem choice_coordinate {m : Nat} {l : FormLiteral} (hl : l∈choiceClause m) :
    ∃ i : Nat,l.1.1=coordMask i := by
  induction m generalizing l with
  | zero => contradiction
  | succ m ih =>
    rcases List.mem_cons.mp hl with rfl | h
    · exact ⟨0,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,e⟩ := ih hu
      exact ⟨i+1,by change false::u.1.1=coordMask (i+1); rw [e]; rfl⟩

theorem conditional_coordinate {m : Nat} {c : List FormLiteral}
    (hc : ∀ l∈c,∃ i : Nat,l.1.1=coordMask i) :
    CoordOnly (conditionalReject m c) := by
  intro d hd l hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  simp at hl
  rcases hl with rfl | rfl
  · exact ⟨0,rfl⟩
  · obtain ⟨i,e⟩ := hc u hu
    exact ⟨m+1+i,by change List.replicate (m+1) false++u.1.1=coordMask (m+1+i); rw [e,coord_prefix_mask]⟩

theorem selector_coordinate {g : FormCNF} (hg : CoordOnly g) :
    CoordOnly (selectorChecks g) := by
  induction g with
  | nil => intro c hc; contradiction
  | cons c g ih =>
    exact coord_append (conditional_coordinate (hg c (by simp)))
      (prefix_coordinate (ih (fun d hd => hg d (by simp [hd]))) 1)

theorem implication_coordinate {f g : FormCNF} (hf : CoordOnly f) (hg : CoordOnly g) :
    CoordOnly (implicationInstance f g) := by
  unfold implicationInstance
  refine coord_append (coord_append (prefix_coordinate hf _) ?_) (selector_coordinate hg)
  intro c hc l hl
  simp at hc
  subst c
  exact choice_coordinate hl

theorem period_coordinate {f : FormCNF} (hf : CoordOnly f) (k : Bits) :
    CoordOnly (periodInstance k f) :=
  implication_coordinate hf (translate_coordinate hf k)

def ordinaryPeriodInstance (k : Bits) (f : Formula) : Formula :=
  ordinaryFormula (periodInstance k (liftOrdinary f))

theorem ordinary_period_instance_sat {n : Nat} {k : Bits} {f : Formula}
    (hf : BooleanPolynomial.Bounded n f) (hk : k.length=n) :
    Satisfiable (ordinaryPeriodInstance k f) ↔
      ∃ a : Bits,a.length=n ∧ BooleanPolynomial.formulaSat a f≠BooleanPolynomial.formulaSat (addBits a k) f := by
  let g := periodInstance k (liftOrdinary f)
  have coord := period_coordinate (lift_ordinary_coordinate f) k
  have bound := ordinary_formula_bounded coord (period_instance_bounded (lift_ordinary_bounded hf) k)
  rw [ordinaryPeriodInstance,BooleanPolynomial.bounded_sat bound]
  have e : (∃ w : Bits,w.length=(liftOrdinary f).length+n ∧ BooleanPolynomial.formulaSat w (ordinaryFormula g)=true) ↔
      (∃ w : Bits,w.length=(liftOrdinary f).length+n ∧ testForms g w=true) := by
    constructor <;> rintro ⟨w,hw,yes⟩ <;> refine ⟨w,hw,?_⟩
    · rwa [ordinary_formula_exact coord] at yes
    · rwa [ordinary_formula_exact coord]
  rw [e,period_instance_sat hk]
  simp only [SemanticPeriod,hk,true_and,lift_ordinary_test]
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    apply no
    intro a ha
    apply Classical.byContradiction
    intro ne
    exact absent ⟨a,ha,Ne.symm ne⟩
  · rintro ⟨a,ha,ne⟩ all
    exact ne (all a ha).symm

theorem ordinary_period_language {n : Nat} {k : Bits} {f : Formula}
    (hf : BooleanPolynomial.Bounded n f) (hk : k.length=n) :
    LanguageOfCNF (formulaCode (ordinaryPeriodInstance k f)) ↔
      ∃ a : Bits,a.length=n ∧ BooleanPolynomial.formulaSat a f≠BooleanPolynomial.formulaSat (addBits a k) f := by
  rw [language_iff_sat,ordinary_period_instance_sat hf hk]

end PvsNP.CNF.Affine.Fourier
