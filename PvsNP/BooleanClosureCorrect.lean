import PvsNP.BooleanClosureSaturate

/-! Completeness for the exact normalized, scope-guarded degree
calculus, not for arbitrary degrees. A fixed-point basis contains
every consequence of every verified numbered capped derivation. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

theorem span_of_combination {n d : Nat} {ps qs : List Poly}
    (inc : ∀ q∈qs,InSpan n d ps q) (a : Bits) (al : a.length=qs.length) :
    InSpan n d ps (combo a qs) := in_span_mono inc (in_span_combo al)

theorem span_combo_equiv {n d : Nat} {ps : List Poly} {p : Poly}
    (h : BasisOK n d ps) (cap : degreeOK n d p=true) (mem : InSpan n d ps p) :
    ∃ w : Bits,w.length=ps.length ∧ Equivalent n (combo w ps) p := by
  obtain ⟨w,wl,eq⟩ := mem
  refine ⟨w,by simpa [vectors] using wl,?_⟩
  apply low_equiv (combo_degree h.1 w) cap
  rw [combo_coefficients]
  exact eq

theorem span_combo_sound {n d : Nat} {ps : List Poly} {p : Poly} {a : Bits}
    (h : BasisOK n d ps) (cap : degreeOK n d p=true) (mem : InSpan n d ps p)
    (al : a.length=n) (zero : ∀ q∈ps,odd (eval a q)=false) :
    odd (eval a p)=false := by
  obtain ⟨w,_,e⟩ := span_combo_equiv h cap mem
  rw [←e a al]
  exact combo_zero zero

theorem span_add_poly {n d : Nat} {ps : List Poly} {p q : Poly}
    (hp : Fits n p) (hq : Fits n q) (a : InSpan n d ps p) (b : InSpan n d ps q) :
    InSpan n d ps (reduce (p++q)) := by
  have fit : Fits n (p++q) := fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)
  unfold InSpan
  rw [reduce_coefficients (low_len n d) fit,coeff_append]
  exact span_add (vectors_width n d ps) a b

theorem product_equiv {n : Nat} {p q : Poly} {l : Literal}
    (hp : Fits n p) (hq : Fits n q) (e : Equivalent n p q) :
    Equivalent n (mul p (literalFalse n l)) (mul q (literalFalse n l)) := by
  intro a al
  subst n
  rw [eval_mul hp (fits_literal _ _),eval_mul hq (fits_literal _ _),odd_mul,odd_mul,e a rfl]

theorem fixed_multiply {n d : Nat} {ps : List Poly} {p : Poly} {l : Literal}
    (h : BasisOK n d ps) (fixed : round n d ps=ps) (hl : l.index<n)
    (cap : degreeOK n d p=true) (mem : InSpan n d ps p)
    (ok : degreeOK n d (product n p l)=true) : InSpan n d ps (product n p l) := by
  obtain ⟨w,wl,e⟩ := span_combo_equiv h cap mem
  have fit := degreeOK_fits (combo_degree h.1 w)
  have pf := degreeOK_fits cap
  have e1 := product_equiv (l := l) fit pf e
  have e2 : Equivalent n (mul (combo w ps) (literalFalse n l)) (product n p l) :=
    fun a al => (e1 a al).trans (odd_reduce a _).symm
  have legal : degreeOK n d (product n (combo w ps) l)=true :=
    degree_of_equiv (fits_mul fit (fits_literal _ _)) (degreeOK_fits ok) e2 ok
  obtain ⟨a,al,re⟩ := operator_complete h.1 w wl legal
  have span := span_of_combination (fixed_consequences h fixed hl) a al
  have equiv : Equivalent n (combo a (consequences n d ps l)) (product n p l) := by
    intro a' al'
    exact (re a' al').trans ((odd_reduce a' _).trans (e2 a' al'))
  exact (in_span_equiv (degreeOK_fits (combo_degree (consequence_cap h.1) a))
    (degreeOK_fits ok) equiv).mp span

def initial (n d : Nat) (f : Formula) : List Poly :=
  (f.filter fun c => (InterfaceTable.clauseScope c).length≤d).map fun c => reduce (clauseFalse n c)

theorem initial_cap {n d : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f) :
    ∀ p∈initial n d f,degreeOK n d p=true := by
  intro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  obtain ⟨mem,cap⟩ := List.mem_filter.mp hc
  have old : degreeOK n d (clauseFalse n c)=true := by
    apply degreeOK_iff.mpr
    refine ⟨fits_clause_false _ _,?_⟩
    intro t ht
    exact ((mem_basis n d t.1).mp (admitted_support (bd c mem) (of_decide_eq_true cap) t ht)).2
  exact degree_of_equiv (fits_clause_false _ _) (fits_clause_false _ _) (fun _ _ => rfl) old

theorem initial_zero {n d : Nat} {f : Formula} {a : Bits} (al : a.length=n)
    (bd : BooleanPolynomial.Bounded n f) (sat : formulaSat a f=true) :
    ∀ p∈initial n d f,odd (eval a p)=false := by
  intro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  have mem := (List.mem_filter.mp hc).1
  subst n
  rw [odd_reduce,eval_clause_false a c (bd c mem),List.all_eq_true.mp sat c mem]
  rfl

def finalBasis (n d : Nat) (f : Formula) : List Poly :=
  saturate n d ((basis n d).length+1) (extend n d [] (initial n d f))

theorem final_spec {n d : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f) :
    BasisOK n d (finalBasis n d f) ∧ round n d (finalBasis n d f)=finalBasis n d f ∧
      (∀ p∈initial n d f,InSpan n d (finalBasis n d f) p) := by
  have ext := extend_spec (empty_basis n d) (initial_cap (d := d) bd)
  have sat := saturate_exact ext.1 (by omega : (basis n d).length+1≤
    (basis n d).length+1+(extend n d [] (initial n d f)).length)
  exact ⟨sat.1,sat.2.2,fun p hp => in_span_mono (fun q hq => generator_in_span (sat.2.1 hq)) (ext.2.2.1 p hp)⟩

theorem insert_zero {n d : Nat} {ps : List Poly} {p : Poly} {a : Bits}
    (h : ∀ q∈ps,odd (eval a q)=false) (hp : odd (eval a p)=false) :
    ∀ q∈insert n d ps p,odd (eval a q)=false := by
  intro q hq
  unfold insert at hq
  split at hq
  · exact h q hq
  · rcases List.mem_cons.mp hq with rfl|hq
    · exact hp
    · exact h q hq

theorem extend_zero {n d : Nat} {ps qs : List Poly} {a : Bits}
    (h : ∀ q∈ps,odd (eval a q)=false) (hp : ∀ q∈qs,odd (eval a q)=false) :
    ∀ q∈extend n d ps qs,odd (eval a q)=false := by
  induction qs generalizing ps with
  | nil => exact h
  | cons p qs ih =>
    exact ih (insert_zero h (hp p (by simp))) (fun q hq => hp q (by simp [hq]))

theorem round_zero {n d : Nat} {ps : List Poly} {a : Bits} (al : a.length=n)
    (h : BasisOK n d ps) (zero : ∀ q∈ps,odd (eval a q)=false) :
    ∀ q∈round n d ps,odd (eval a q)=false := by
  apply extend_zero zero
  intro q hq
  obtain ⟨l,_,hm⟩ := List.mem_flatMap.mp hq
  exact consequence_zero al h.1 zero q hm

theorem saturate_zero {n d k : Nat} {ps : List Poly} {a : Bits}
    (al : a.length=n) (h : BasisOK n d ps) (zero : ∀ q∈ps,odd (eval a q)=false) :
    ∀ q∈saturate n d k ps,odd (eval a q)=false := by
  induction k generalizing ps with
  | zero => exact zero
  | succ k ih =>
    change ∀ q∈(if (round n d ps).length=ps.length then ps else saturate n d k (round n d ps)),odd (eval a q)=false
    by_cases eq : (round n d ps).length=ps.length
    · simp only [eq,ite_true]
      exact zero
    · simp only [eq,ite_false]
      exact ih (round_spec h).1 (round_zero al h zero)

def detect (n d : Nat) (f : Formula) : Bool :=
  Refutation.boundedCheck n f &&
    member (basis n d).length (vectors n d (finalBasis n d f)) (coefficients (basis n d) (constant n 1))

theorem detect_sound {n d : Nat} {f : Formula} (h : detect n d f=true) : ¬ Satisfiable f := by
  obtain ⟨check,yes⟩ := Bool.and_eq_true_iff.mp h
  have bd := (Refutation.bounded_check_iff n f).mp check
  have fin := final_spec (d := d) bd
  have ext := extend_spec (empty_basis n d) (initial_cap (d := d) bd)
  have mem := (member_exact (vectors_width n d (finalBasis n d f))
    (coefficient_length (basis n d) (constant n 1))).mp yes
  rintro sat
  obtain ⟨a,al,ok⟩ := (bounded_sat bd).mp sat
  have zeros := saturate_zero (k := (basis n d).length+1) al ext.1 (extend_zero (by simp) (initial_zero (d := d) al bd ok))
  have e := span_combo_sound fin.1 (degree_constant n d) mem al zeros
  rw [←al,eval_constant] at e
  contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
