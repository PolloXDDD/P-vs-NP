import PvsNP.BooleanPCExtensionTransfer

/-! A derived bit equation permits restriction of any derived row
without increasing its degree. The Boolean derivative drops one
degree before multiplication by the bit equation. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def bitEquation (n i : Nat) (b : Bool) : Poly :=
  product n (constant n 1) ⟨i,b⟩

theorem bit_equation_cap (n i : Nat) (b : Bool) :
    degreeOK n 1 (bitEquation n i b)=true := gate_cap (degree_constant n 0) _

theorem bit_equation_eval {n i : Nat} {a : Bits} (al : a.length=n) (hi : i<n) (b : Bool) :
    odd (eval a (bitEquation n i b))=Bool.xor (value a i) b := by
  rw [bitEquation,eval_product_odd (fits_constant n 1) al hi,const_eval_odd al]
  change (true && !(value a i==b))=Bool.xor (value a i) b
  cases value a i <;> cases b <;> rfl

def derivativeRaw (i : Nat) (p : Poly) : Poly :=
  (p.filter fun t => value t.1 i).map fun t => (t.1.set i false,t.2)

def booleanDerivative (i : Nat) (p : Poly) : Poly := reduce (derivativeRaw i p)

theorem derivative_cap {n d : Nat} {p : Poly} (pc : degreeOK n (d+1) p=true) (i : Nat) :
    degreeOK n d (booleanDerivative i p)=true := by
  apply cap_reduce
  obtain ⟨fit,deg⟩ := degreeOK_iff.mp pc
  apply degreeOK_iff.mpr
  constructor
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact List.length_set.trans (fit u (List.mem_filter.mp hu).1)
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨mem,bit⟩ := List.mem_filter.mp hu
    have w := clear_weight u.1 i
    rw [bit] at w
    have h := deg u mem
    change weight (u.1.set i false)≤d
    simp at w
    omega

theorem derivative_eval_raw {n : Nat} {p : Poly} {a : Bits} (fit : Fits n p)
    (al : a.length=n) {i : Nat} (hi : i<n) :
    odd (eval a (derivativeRaw i p))=
      Bool.xor (odd (eval (a.set i false) p)) (odd (eval (a.set i true) p)) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun u hu => fit u (by simp [hu]))
    have e0 := contained_set (s := t.1) (a := a) (i := i) ((fit t (by simp)).trans al.symm) (by omega) false
    have e1 := contained_set (s := t.1) (a := a) (i := i) ((fit t (by simp)).trans al.symm) (by omega) true
    unfold derivativeRaw
    rw [List.filter_cons]
    cases bit : value t.1 i
    · simp only [Bool.false_eq_true,ite_false]
      change odd (eval a (derivativeRaw i ts))=_
      rw [tail,eval,eval,odd_add,odd_add,e0,e1,bit]
      simp only [Bool.not_false,Bool.true_or,Bool.true_and]
      cases odd (t.2*indicator (contained (t.1.set i false) a)) <;>
        cases odd (eval (a.set i false) ts) <;> cases odd (eval (a.set i true) ts) <;> rfl
    · simp only [ite_true,List.map_cons,eval]
      change odd (t.2*indicator (contained (t.1.set i false) a)+eval a (derivativeRaw i ts))=_
      rw [odd_add,tail,odd_add,odd_add,e0,e1,bit]
      simp only [Bool.not_true,Bool.false_or,Bool.false_and,Bool.true_and,indicator,Bool.false_eq_true,ite_false,Int.mul_zero,odd_zero,Bool.false_xor]
      cases odd (t.2*if contained (t.1.set i false) a=true then 1 else 0) <;>
        cases odd (eval (a.set i false) ts) <;> cases odd (eval (a.set i true) ts) <;> rfl

theorem derivative_eval {n : Nat} {p : Poly} {a : Bits} (fit : Fits n p)
    (al : a.length=n) {i : Nat} (hi : i<n) :
    odd (eval a (booleanDerivative i p))=
      Bool.xor (odd (eval (a.set i false) p)) (odd (eval (a.set i true) p)) := by
  rw [booleanDerivative,odd_reduce,derivative_eval_raw fit al hi]

theorem bit_restriction_equiv {n d i : Nat} {p : Poly}
    (pc : degreeOK n (d+1) p=true) (hi : i<n) (b : Bool) :
    Equivalent n (reduce (p++mul (bitEquation n i b) (booleanDerivative i p)))
      (restricted i b p) := by
  have pf := degreeOK_fits pc
  have df := degreeOK_fits (derivative_cap pc i)
  intro a al
  have bf : Fits a.length (bitEquation n i b) := by rw [al]; exact degreeOK_fits (bit_equation_cap n i b)
  rw [odd_reduce,eval_append,odd_add,eval_mul bf (al ▸ df),odd_mul,
    bit_equation_eval al hi,derivative_eval pf al hi,restricted_eval pf al hi]
  cases e : value a i
  · rw [set_when_value (by omega) false e]
    cases b
    all_goals try rw [set_when_value (by omega) false e]
    all_goals cases odd (eval a p) <;> cases odd (eval (a.set i true) p) <;> rfl
  · rw [set_when_value (by omega) true e]
    cases b
    all_goals try rw [set_when_value (by omega) true e]
    all_goals cases odd (eval a p) <;> cases odd (eval (a.set i false) p) <;> rfl

theorem Derivable.substitute_bit {n d i : Nat} {inputs : List Poly} {p : Poly}
    (row : Derivable n (d+1) inputs p) (hi : i<n) (b : Bool)
    (bit : Derivable n (d+1) inputs (bitEquation n i b)) :
    Derivable n (d+1) inputs (restricted i b p) := by
  have qcap := derivative_cap row.cap i
  have unit : ∀ t∈booleanDerivative i p,t.2=1 := fun _ ht => reduce_one ht
  have correction := bit.poly_mul (bit_equation_cap n i b) qcap unit (by omega : 1+d≤d+1)
  exact .equiv (.add row correction) (restricted_cap row.cap i b)
    (bit_restriction_equiv row.cap hi b)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
