import PvsNP.BooleanPCResizeTrace
import PvsNP.GridGrowth

/-! The sparse obstruction survives arbitrary ambient dimensions
and is superpolynomial in the actual unary CNF input bit length.
This is a bound on explicit normalized rows, not instruction
count in a compressed proof encoding. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

theorem width_three_trace_barrier {n : Nat} (large : 3*sparseScale≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ detect n n f=true ∧
      (∀ m d rows,BooleanPolynomial.Bounded m f →
        RefutingTrace m d (polynomialInputs m f) rows →
        2^(sparseExponent n)≤sparseSize rows) := by
  have big : 4*radiusConstant≤n := Nat.le_trans (by decide) large
  obtain ⟨f,bd,width,len,unsat,_,barrier⟩ := width_three_linear_family big
  obtain ⟨b3,bn,cover,under⟩ := sparse_parameters large
  have scope := scope_width_three width
  have inputcap := polynomial_inputs_cap bd (fun c hc => Nat.le_trans (scope c hc) b3)
  refine ⟨f,bd,width,len,unsat,(detect_full bd).mpr unsat,?_⟩
  intro m d rows bm trace
  apply Nat.le_of_not_gt
  intro small
  have mapped := trace.resize bm bd
  have small' := Nat.lt_of_le_of_lt (resize_size_le n rows) small
  have ref := size_degree_tradeoff bn sparse_scale_pos cover mapped inputcap small'
  have detected := derivable_refutation_detect bd (fun c hc => Nat.le_trans (scope c hc) (by omega)) ref
  rw [barrier _ under] at detected
  contradiction

theorem width_three_all_dimensions {q : Nat} (qp : 0<q) :
    let n := sparseFamilyDimension q
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ detect n n f=true ∧
      (∀ m d rows,BooleanPolynomial.Bounded m f →
        RefutingTrace m d (polynomialInputs m f) rows → 2^q≤sparseSize rows) := by
  have three : 3≤sparseScale*q+1 := by
    have le := Nat.mul_le_mul_left sparseScale (show 1≤q by omega)
    have two : 2≤sparseScale := by decide
    simp at le
    omega
  have large : 3*sparseScale≤sparseFamilyDimension q := by
    rw [Nat.mul_comm 3 sparseScale]
    exact Nat.mul_le_mul_left _ three
  have h := width_three_trace_barrier large
  rw [sparse_family_exponent] at h
  exact h

theorem width_three_literal_count {f : Formula} (width : ∀ c∈f,c.length=3) :
    literalCount f=3*f.length := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [literalCount,List.flatten_cons,List.length_append,List.length_cons] at ih ⊢
    rw [width c (by simp),ih (fun p hp => width p (by simp [hp]))]
    omega

theorem width_three_code_bound {n : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f)
    (width : ∀ c∈f,c.length=3) (len : f.length=6*n) :
    (formulaCode f).length+1≤80*(n+1)^2 := by
  have h := formula_length_le f n (fun l hl => by
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hl
    exact Nat.le_of_lt (bd c hc l hm))
  rw [width_three_literal_count width,len] at h
  rw [Nat.add_mul (2*n) 4 (3*(6*n))] at h
  have a : 2*n*(3*(6*n))=36*(n*n) := by
    calc
      _ = (2*3*6)*(n*n) := by ac_rfl
      _ = _ := rfl
  have b : 4*(3*(6*n))=72*n := by rw [←Nat.mul_assoc,←Nat.mul_assoc]
  rw [a,b] at h
  have rhs : 80*(n+1)^2=80*(n*n)+160*n+80 := by
    rw [Nat.pow_two,Nat.mul_add (n+1) n 1,Nat.mul_one,Nat.add_mul n 1 n,Nat.one_mul]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega
  rw [rhs]
  omega

theorem dimension_power_general (L t : Nat) :
    L*(L*2^t+1)+1≤2^(2*L+2+t) := by
  let q := 2^t
  have one : 1≤q := Nat.one_le_pow _ _ (by decide)
  have dim : L*(L*q+1)+1≤(L+1)*(L+1)*q := by
    change L*(L*q+1)+1≤_
    rw [Nat.mul_add,Nat.mul_one]
    have eq : (L+1)*(L+1)*q=L*L*q+2*L*q+q := by
      rw [Nat.mul_add (L+1) L 1,Nat.mul_one,Nat.add_mul L 1 L,Nat.one_mul]
      rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
      rw [show 2*L*q=L*q+L*q by rw [show 2=1+1 by decide,Nat.add_mul,Nat.one_mul,Nat.add_mul]]
      omega
    rw [eq,Nat.mul_assoc L L q]
    have h := Nat.mul_le_mul_left L one
    have h' : L≤2*L*q := by
      have le : L*q≤2*L*q := Nat.mul_le_mul_right q (by omega)
      exact Nat.le_trans (by simpa using h) le
    omega
  have plus : L+1≤2^(L+1) := Nat.le_of_lt Nat.lt_two_pow_self
  have e := Nat.mul_le_mul_right q (Nat.mul_le_mul plus plus)
  have target : 2^(L+1)*2^(L+1)*q=2^(2*L+2+t) := by
    unfold q
    rw [←Nat.pow_add,←Nat.pow_add]
    have he : (L+1)+(L+1)+t=2*L+2+t := by omega
    rw [he]
  exact Nat.le_trans dim (target ▸ e)

theorem sparse_dimension_power (t : Nat) :
    sparseFamilyDimension (2^t)+1≤2^(2*sparseScale+2+t) :=
  dimension_power_general sparseScale t

theorem encoded_power_bound {t : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded (sparseFamilyDimension (2^t)) f)
    (width : ∀ c∈f,c.length=3) (len : f.length=6*sparseFamilyDimension (2^t)) :
    (formulaCode f).length+1≤2^(4*sparseScale+11+2*t) := by
  have h := width_three_code_bound bd width len
  have pow := Nat.pow_le_pow_left (sparse_dimension_power t) 2
  have e := Nat.mul_le_mul (by decide : 80≤2^7) pow
  rw [←Nat.pow_mul,←Nat.pow_add] at e
  have exp : 7+(2*sparseScale+2+t)*2=4*sparseScale+11+2*t := by omega
  rw [exp] at e
  exact Nat.le_trans h e

theorem explicit_sparse_no_polynomial (coef degree : Nat) :
    ∃ n f, BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ¬LanguageOfCNF (formulaCode f) ∧ detect n n f=true ∧
      (∀ m d rows,BooleanPolynomial.Bounded m f →
        RefutingTrace m d (polynomialInputs m f) rows →
        coef*((formulaCode f).length+1)^degree<sparseSize rows) := by
  obtain ⟨t,ht⟩ := DecisionDiagram.Grid.exp_beats_affine (2*degree) (coef+(4*sparseScale+11)*degree)
  let q := 2^t
  let n := sparseFamilyDimension q
  obtain ⟨f,bd,width,len,unsat,full,barrier⟩ := width_three_all_dimensions (q := q) (Nat.two_pow_pos t)
  refine ⟨n,f,bd,width,len,unsat,fun h => unsat ((language_iff_sat f).mp h),full,?_⟩
  intro m d rows bm trace
  have enc := encoded_power_bound bd width len
  have c : coef≤2^coef := Nat.le_of_lt Nat.lt_two_pow_self
  have le := Nat.mul_le_mul c (Nat.pow_le_pow_left enc degree)
  rw [←Nat.pow_mul,←Nat.pow_add] at le
  have exp : coef+(4*sparseScale+11+2*t)*degree=
      2*degree*t+(coef+(4*sparseScale+11)*degree) := by
    rw [Nat.add_mul (4*sparseScale+11) (2*t) degree]
    have e : (2*t)*degree=2*degree*t := by ac_rfl
    rw [e]
    omega
  rw [exp] at le
  have lt := Nat.pow_lt_pow_right (by decide : 1<2) ht
  exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le lt (barrier m d rows bm trace))

theorem numbered_sparse_no_polynomial (coef degree : Nat) :
    ∃ f,¬Satisfiable f ∧ ¬LanguageOfCNF (formulaCode f) ∧
      (∀ m d ss rows,Calculus.verify m d f ss=true → replay m d f ss []=some rows →
        coef*((formulaCode f).length+1)^degree<sparseSize rows) := by
  obtain ⟨n,f,_,_,_,unsat,notLang,_,barrier⟩ := explicit_sparse_no_polynomial coef degree
  refine ⟨f,unsat,notLang,?_⟩
  intro m d ss rows ok run
  have bm := (Refutation.bounded_check_iff m f).mp (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨out,replayOut,trace⟩ := checked_refuting_trace ok
  have e := Option.some.inj (run.symm.trans replayOut)
  subst out
  exact barrier m d rows bm trace

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
