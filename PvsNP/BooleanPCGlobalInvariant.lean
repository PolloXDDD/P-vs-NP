import PvsNP.BooleanPCGlobalProduct

/-! Extend monomial multiplication compatibility linearly.
The spare degree layer is used on individual products, allowing
cancellations in the actual capped calculus without assuming
those individual products already fit the smaller cap. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Triangular (Vector zero add Below)
open ParityProjection (words words_nodup)
open DecisionDiagram.Branching.CoverTable (union)

theorem global_nil {n r D : Nat} {f : Formula} (plan : SupportPlan n r D f) :
    globalReduce plan []=zero := extendRows_nil _ _

theorem global_single {n r D : Nat} {f : Formula} (plan : SupportPlan n r D f)
    {s : Bits} (sl : s.length=n) (c : Int) :
    globalReduce plan [(s,c)]=(if odd c then globalRow plan s else zero) :=
  extendRows_single _ (words_nodup n) (cube_member sl) c

theorem times_var_single (n i : Nat) (s : Bits) (c : Int) :
    timesVar n i [(s,c)]=[(union s (variableMask n i),c)] := by
  simp [timesVar,varPoly,mul,mulTerm]

theorem global_product_rep {n r a b D d i : Nat} {f : Formula}
    (plan : SupportPlan n r D f) (bd : BooleanPolynomial.Bounded n f)
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r)
    (hi : i<n) (margin : d+1≤D) {p : Poly} (pc : degreeOK n d p=true) :
    ∃ q : Poly,degreeOK n d q=true ∧ coord n q=globalReduce plan p ∧
      globalReduce plan (timesVar n i p)=globalReduce plan (timesVar n i q) := by
  induction p with
  | nil => exact ⟨[],rfl,by rw [coord_nil,global_nil],rfl⟩
  | cons t ts ih =>
    obtain ⟨pf,pd⟩ := degreeOK_iff.mp pc
    have tf := pf t (by simp)
    have td := pd t (by simp)
    have tsc : degreeOK n d ts=true := degreeOK_iff.mpr
      ⟨fun u hu => pf u (by simp [hu]),fun u hu => pd u (by simp [hu])⟩
    obtain ⟨v,vc,ve,vx⟩ := ih tsc
    rcases t with ⟨s,c⟩
    change weight s≤d at td
    have ul : (union s (variableMask n i)).length=n := union_length tf (variable_mask_length _ _)
    by_cases oddc : odd c=true
    · obtain ⟨q,qc,qe,qv,qvars⟩ := global_row_rep plan bd tf (by omega : weight s≤D)
      have prod := global_monomial_product plan bd ex apos budget hi tf
        (by omega : weight s+1≤D) qc qv qvars
      refine ⟨q++v,cap_append (cap_mono qc td) vc,?_,?_⟩
      · change coord n (q++v)=globalReduce plan ([(s,c)]++ts)
        rw [coord_append,qe,ve,global_linear,global_single plan tf c,oddc]
        rfl
      · change globalReduce plan (timesVar n i ([(s,c)]++ts))=globalReduce plan (timesVar n i (q++v))
        rw [times_var_append,times_var_append,global_linear,global_linear,vx,
          times_var_single,global_single plan ul c,oddc,←prod,times_var_mono]
        rw [monomial,global_single plan ul 1,odd_one]
    · refine ⟨v,vc,?_,?_⟩
      · change coord n v=globalReduce plan ([(s,c)]++ts)
        rw [ve,global_linear,global_single plan tf c,ite_eq_right oddc,Triangular.add_comm,Triangular.add_zero]
      · change globalReduce plan (timesVar n i ([(s,c)]++ts))=globalReduce plan (timesVar n i v)
        rw [times_var_append,global_linear,times_var_single,global_single plan ul c,
          ite_eq_right oddc,Triangular.add_comm,Triangular.add_zero,vx]

theorem global_variable_zero {n r a b D d i : Nat} {f : Formula}
    (plan : SupportPlan n r D f) (bd : BooleanPolynomial.Bounded n f)
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r)
    (hi : i<n) (margin : d+1≤D) {p : Poly} (pc : degreeOK n d p=true)
    (z : globalReduce plan p=zero) :
    globalReduce plan (timesVar n i p)=zero := by
  obtain ⟨q,qc,qe,eq⟩ := global_product_rep plan bd ex apos budget hi margin pc
  rw [eq]
  have qzero := coord_zero_eval (degreeOK_fits qc) (qe.trans z)
  have vz : Equivalent n (timesVar n i q) [] := by
    intro a al
    have e := eval_mul (a := a) (p := q) (q := varPoly n i)
      (by rw [al]; exact degreeOK_fits qc) (by rw [al]; exact fits_variable _ _)
    rw [timesVar,e,odd_mul,qzero a al]
    rfl
  rw [global_equiv plan (times_var_fit (degreeOK_fits qc)) (by simp [Fits]) vz,global_nil]

theorem global_literal_zero {n r a b D d : Nat} {f : Formula}
    (plan : SupportPlan n r D f) (bd : BooleanPolynomial.Bounded n f)
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r)
    (margin : d+1≤D) {p : Poly} (pc : degreeOK n d p=true) {l : Literal} (hl : l.index<n)
    (z : globalReduce plan p=zero) :
    globalReduce plan (mul p (literalFalse n l))=zero := by
  rcases l with ⟨i,sign⟩
  cases sign
  · exact global_variable_zero plan bd ex apos budget hl margin pc z
  · have vz := global_variable_zero plan bd ex apos budget hl margin pc z
    have eq : Equivalent n (mul p (literalFalse n ⟨i,true⟩))
        (p++timesVar n i p) := by
      intro a al
      have h := complement_eq_variable_sum (degreeOK_fits pc) hl a al
      rw [eval_append,odd_add] at h
      simp only [product,odd_reduce] at h
      rw [eval_append,odd_add]
      exact h.symm
    rw [global_equiv plan (fits_mul (degreeOK_fits pc) (fits_literal _ _))
      (fits_append' (degreeOK_fits pc) (times_var_fit (degreeOK_fits pc))) eq,
      global_linear,z,vz,Triangular.add_zero]

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
