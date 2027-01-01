import PvsNP.BooleanPCGlobalAxioms

/-! Compatibility of the global reduction with one variable
multiplication, first on individual monomials. Degree D provides
one spare layer for these products. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Triangular (Vector zero add Below)
open ParityProjection (value words words_nodup)
open DecisionDiagram.Branching.CoverTable (union)

theorem global_row_rep {n r D : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (bd : BooleanPolynomial.Bounded n f) {s : Bits} (sl : s.length=n) (sd : weight s≤D) :
    ∃ q : Poly,degreeOK n (weight s) q=true ∧ coord n q=globalRow plan s ∧
      Vanishes n (selectedFormula f (plan.atMask s)) (monomial s++q) ∧
      ∀ t∈q,localVariables f (plan.atMask s) s t.1 := by
  let T := plan.atMask s
  let S := idealSpace n (selectedFormula f T)
  have sup := plan.valid s sl sd
  obtain ⟨p,pf,eq⟩ := normal_has_poly (f := selectedFormula f T) (monomial_fit sl) (degreePrefix n D)
  let q := reduce p
  have qf := fits_reduce pf
  have qe : coord n q=globalRow plan s := (coord_equiv qf pf (reduce_equiv n p)).trans eq
  have mc : degreeOK n (weight s) (monomial s)=true := degreeOK_iff.mpr
    ⟨monomial_fit sl,fun t ht => by
      have e : t=(s,1) := by simpa [monomial] using ht
      simp [e]⟩
  have qcap : degreeOK n (weight s) q=true := by
    apply reduce_from_prefix pf
    rw [eq]
    exact Triangular.normal_prefix (coord_degree mc)
  refine ⟨q,qcap,qe,?_,?_⟩
  · apply (ideal_space_mem_iff (fits_append' (monomial_fit sl) qf)).mp
    rw [coord_append,qe]
    exact Triangular.normal_diff S _ _
  · intro t ht
    have tl := qf t ht
    have c : coord n q (monomialRank n t.1)=true := by
      rw [coord_rank tl,coefficient_unique (reduce_unique p) ht,reduce_one ht,odd_one]
    rw [qe] at c
    have allowed := local_normal_allowed bd sup.1.1.2.1 sl ((rank_degree sl).mpr sd)
    obtain ⟨u,ul,eq,_,vars⟩ := allowed _ c
    have e := rank_injective ul tl eq
    simpa [e] using vars

def timesVar (n i : Nat) (p : Poly) : Poly := mul p (varPoly n i)

theorem times_var_fit {n i : Nat} {p : Poly} (pf : Fits n p) :
    Fits n (timesVar n i p) := fits_mul pf (fits_variable _ _)

theorem times_var_cap {n d i : Nat} {p : Poly} (pc : degreeOK n d p=true) :
    degreeOK n (d+1) (timesVar n i p)=true := by
  exact product_degree (l := ⟨i,false⟩) pc

theorem times_var_mono (n i : Nat) (s : Bits) :
    timesVar n i (monomial s)=monomial (union s (variableMask n i)) := by
  simp [timesVar,monomial,varPoly,mul,mulTerm]

theorem times_var_append (n i : Nat) (p q : Poly) :
    timesVar n i (p++q)=timesVar n i p++timesVar n i q := mul_append p q _

theorem times_var_vanish {n i : Nat} {f : Formula} {p : Poly}
    (pf : Fits n p) (pv : Vanishes n f p) :
    Vanishes n f (timesVar n i p) := by
  intro a al sat
  have e := eval_mul (a := a) (p := p) (q := varPoly n i) (by rw [al]; exact pf) (by rw [al]; exact fits_variable _ _)
  rw [timesVar,e,odd_mul,pv a al sat]
  rfl

theorem union_length {n : Nat} {s t : Bits} (sl : s.length=n) (tl : t.length=n) :
    (union s t).length=n := by simp [union,sl,tl]

theorem union_mask_vars {n i : Nat} {s : Bits} (sl : s.length=n) :
    ∀ j∈maskVariables (union s (variableMask n i)),j∈maskVariables s ∨ j=i := by
  intro j hj
  obtain ⟨jl,bit⟩ := mask_variables_mem.mp hj
  have vl := variable_mask_length n i
  have len : (union s (variableMask n i)).length=n := union_length sl vl
  have lt : j<n := by omega
  rw [union_value _ _ (sl.trans vl.symm),variable_mask_value n i j lt] at bit
  rcases Bool.or_eq_true_iff.mp bit with v|v
  · exact Or.inl (mask_variables_mem.mpr ⟨by omega,v⟩)
  · exact Or.inr ((beq_iff_eq.mp v).symm)

theorem mask_subset_union {n i : Nat} {s : Bits} (sl : s.length=n) :
    maskVariables s⊆maskVariables (union s (variableMask n i)) := by
  intro j hj
  obtain ⟨jl,bit⟩ := mask_variables_mem.mp hj
  have vl := variable_mask_length n i
  have len : (union s (variableMask n i)).length=n := union_length sl vl
  refine mask_variables_mem.mpr ⟨by omega,?_⟩
  rw [union_value _ _ (sl.trans vl.symm),bit]
  rfl

theorem var_in_union {n i : Nat} {s : Bits} (sl : s.length=n) (hi : i<n) :
    i∈maskVariables (union s (variableMask n i)) := by
  have vl := variable_mask_length n i
  have len : (union s (variableMask n i)).length=n := union_length sl vl
  refine mask_variables_mem.mpr ⟨by omega,?_⟩
  rw [union_value _ _ (sl.trans vl.symm),variable_mask_value n i i hi]
  simp

theorem union_mask_degree {n i : Nat} {s : Bits} : weight (union s (variableMask n i))≤weight s+1 :=
  Nat.le_trans (weight_union _ _) (Nat.add_le_add_left (variable_weight _ _) _)

/-- For a monomial with one spare degree layer, replacing it by
its local normal form commutes with global reduction after
multiplication by a variable. -/
theorem global_monomial_product {n r a b D i : Nat} {f : Formula}
    (plan : SupportPlan n r D f) (bd : BooleanPolynomial.Bounded n f)
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r)
    (hi : i<n) {s : Bits} (sl : s.length=n) (sd : weight s+1≤D)
    {q : Poly} (qc : degreeOK n (weight s) q=true)
    (qv : Vanishes n (selectedFormula f (plan.atMask s)) (monomial s++q))
    (qvars : ∀ t∈q,localVariables f (plan.atMask s) s t.1) :
    globalReduce plan (timesVar n i (monomial s))=globalReduce plan (timesVar n i q) := by
  let u := union s (variableMask n i)
  have ul : u.length=n := union_length sl (variable_mask_length _ _)
  have ud : weight u≤D := Nat.le_trans union_mask_degree sd
  let A := plan.atMask u
  have sup := plan.valid u ul ud
  have ss := plan.valid s sl (by omega)
  have inc : plan.atMask s⊆A := support_monotone ss sup (mask_subset_union sl)
  have mc : degreeOK n D (timesVar n i (monomial s))=true := by
    rw [times_var_mono]
    exact degreeOK_iff.mpr ⟨monomial_fit ul,fun t ht => by
      have e : t=(u,1) := by simpa [monomial,u] using ht
      simpa [e] using ud⟩
  have vc : degreeOK n D (timesVar n i q)=true := cap_mono (times_var_cap qc) sd
  have mi : ∀ t∈timesVar n i (monomial s),plan.atMask t.1⊆A := by
    rw [times_var_mono]
    intro t ht
    have e : t=(u,1) := by simpa [monomial,u] using ht
    simp [e,A]
  have qi : ∀ t∈timesVar n i q,plan.atMask t.1⊆A := by
    intro t ht
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have e : w=(variableMask n i,1) := by simpa [varPoly] using hw
    subst w
    let z := union v.1 (variableMask n i)
    have zl : z.length=n := union_length (degreeOK_fits qc v hv) (variable_mask_length _ _)
    have zd : weight z≤D := by
      have w := (degreeOK_iff.mp qc).2 v hv
      exact Nat.le_trans union_mask_degree (by omega)
    apply support_locality ex apos budget
      (by simpa [mask_variables_length] using zd)
      (by simpa [mask_variables_length] using ud)
      (plan.valid z zl zd) sup
    intro j hj
    rcases union_mask_vars (degreeOK_fits qc v hv) j hj with hvj|ji
    · rcases qvars v hv j hvj with hs|obj
      · exact Or.inl (mask_subset_union sl hs)
      · obtain ⟨k,hk,o⟩ := obj
        exact Or.inr ⟨k,inc hk,o⟩
    · subst j
      exact Or.inl (var_in_union sl hi)
  rw [global_agreement plan bd ex apos budget sup.1.1 mc mi,
    global_agreement plan bd ex apos budget sup.1.1 vc qi]
  apply Triangular.normal_congr (coord_degree mc) (coord_degree vc)
  rw [←coord_append,←times_var_append]
  apply (ideal_space_mem_iff (times_var_fit (fits_append' (monomial_fit sl) (degreeOK_fits qc)))).mpr
  exact times_var_vanish (fits_append' (monomial_fit sl) (degreeOK_fits qc)) (vanish_mono_selected inc qv)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
