import PvsNP.BooleanPCCompressedGap
import PvsNP.CircuitCNF

/-! Algebraic normal forms for all constant, unary and binary Boolean
truth tables. A gate is defined by one polynomial of degree at most
two, with at most five square-free monomials including its output. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open ParityProjection (value)

def selectPoly (b : Bool) (p : Poly) : Poly := if b then p else []

theorem select_cap {n d : Nat} {p : Poly} (cap : degreeOK n d p=true) (b : Bool) :
    degreeOK n d (selectPoly b p)=true := by cases b; rfl; exact cap

theorem select_eval (a : Bits) (b : Bool) (p : Poly) :
    odd (eval a (selectPoly b p))=(b && odd (eval a p)) := by
  cases b <;> simp [selectPoly,eval,odd_zero]

theorem select_length (b : Bool) (p : Poly) : (selectPoly b p).length≤p.length := by
  cases b <;> simp [selectPoly]

theorem constant_cap (n : Nat) : degreeOK n 0 (constant n 1)=true := degree_constant n 0

theorem var_cap (n i : Nat) : degreeOK n 1 (varPoly n i)=true := by
  simp [degreeOK,varPoly,variable_mask_length,variable_weight]

theorem var_eval_odd {n i : Nat} {a : Bits} (al : a.length=n) (hi : i<n) :
    odd (eval a (varPoly n i))=value a i := by
  subst n
  rw [eval_variable a i hi]
  simp only [value,List.getElem?_eq_getElem hi,Option.getD_some]
  cases a[i] <;> rfl

theorem const_eval_odd {n : Nat} {a : Bits} (al : a.length=n) :
    odd (eval a (constant n 1))=true := by subst n; rw [eval_constant]; rfl

def gateValuePoly (n : Nat) : Gate → Poly
  | .constant b => selectPoly b (constant n 1)
  | .unary i f =>
      selectPoly (f false) (constant n 1) ++
      selectPoly (Bool.xor (f false) (f true)) (varPoly n i)
  | .binary i j f =>
      selectPoly (f false false) (constant n 1) ++
      selectPoly (Bool.xor (f false false) (f true false)) (varPoly n i) ++
      selectPoly (Bool.xor (f false false) (f false true)) (varPoly n j) ++
      selectPoly (Bool.xor (Bool.xor (f false false) (f true false))
        (Bool.xor (f false true) (f true true))) (mul (varPoly n i) (varPoly n j))

def gateEquation (n out : Nat) (g : Gate) : Poly :=
  reduce (varPoly n out ++ gateValuePoly n g)

theorem gate_value_cap (n : Nat) (g : Gate) : degreeOK n 2 (gateValuePoly n g)=true := by
  have cc := cap_mono (constant_cap n) (by decide : 0≤2)
  have vc (i : Nat) := cap_mono (var_cap n i) (by decide : 1≤2)
  cases g with
  | constant b => exact select_cap cc _
  | unary i f => exact cap_append (select_cap cc _) (select_cap (vc i) _)
  | binary i j f =>
    exact cap_append (cap_append (cap_append (select_cap cc _) (select_cap (vc i) _))
      (select_cap (vc j) _)) (select_cap (mul_cap (var_cap n i) (var_cap n j)) _)

theorem gate_equation_cap (n out : Nat) (g : Gate) : degreeOK n 2 (gateEquation n out g)=true :=
  cap_reduce (cap_append (cap_mono (var_cap n out) (by decide)) (gate_value_cap n g))

theorem gate_value_length (n : Nat) (g : Gate) : (gateValuePoly n g).length≤4 := by
  cases g with
  | constant b => have h := select_length b (constant n 1); simp [constant] at h; exact Nat.le_trans h (by decide)
  | unary i f =>
    have a := select_length (f false) (constant n 1)
    have b := select_length (Bool.xor (f false) (f true)) (varPoly n i)
    change _≤1 at a
    change _≤1 at b
    simp only [gateValuePoly,List.length_append]
    omega
  | binary i j f =>
    have a := select_length (f false false) (constant n 1)
    have b := select_length (Bool.xor (f false false) (f true false)) (varPoly n i)
    have c := select_length (Bool.xor (f false false) (f false true)) (varPoly n j)
    have d := select_length (Bool.xor (Bool.xor (f false false) (f true false))
      (Bool.xor (f false true) (f true true))) (mul (varPoly n i) (varPoly n j))
    change _≤1 at a
    change _≤1 at b
    change _≤1 at c
    change _≤1 at d
    simp only [gateValuePoly,List.length_append]
    omega

theorem reduction_length_le (p : Poly) : (reduce p).length≤p.length := by
  unfold reduce
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Refutation.merge_length _)

theorem gate_equation_length (n out : Nat) (g : Gate) : (gateEquation n out g).length≤5 := by
  have b := gate_value_length n g
  change (reduce (varPoly n out++gateValuePoly n g)).length≤5
  have e : (varPoly n out).length=1 := rfl
  have h' := reduction_length_le (varPoly n out++gateValuePoly n g)
  rw [List.length_append,e] at h'
  omega

theorem bool_xor_gate_unary (f : Bool → Bool) (x : Bool) :
    Bool.xor (f false) (Bool.xor (f false) (f true) && x)=f x := by
  cases x <;> cases f false <;> cases f true <;> rfl

theorem bool_xor_gate_binary (f : Bool → Bool → Bool) (x y : Bool) :
    Bool.xor (Bool.xor (Bool.xor (f false false)
      (Bool.xor (f false false) (f true false) && x))
      (Bool.xor (f false false) (f false true) && y))
      (Bool.xor (Bool.xor (f false false) (f true false))
        (Bool.xor (f false true) (f true true)) && (x && y))=f x y := by
  cases x <;> cases y <;> cases f false false <;> cases f true false <;>
    cases f false true <;> cases f true true <;> rfl

theorem gate_value_eval {n k : Nat} {g : Gate} {a : Bits} (al : a.length=n)
    (valid : g.valid k) (kn : k≤n) :
    odd (eval a (gateValuePoly n g))=g.eval (value a) := by
  cases g with
  | constant b => rw [gateValuePoly,select_eval,const_eval_odd al]; cases b <;> rfl
  | unary i f =>
    have hi : i<n := Nat.lt_of_lt_of_le valid kn
    rw [gateValuePoly,eval_append,odd_add,select_eval,select_eval,const_eval_odd al,var_eval_odd al hi]
    simp only [Bool.and_true]
    exact bool_xor_gate_unary f _
  | binary i j f =>
    have hi : i<n := Nat.lt_of_lt_of_le valid.1 kn
    have hj : j<n := Nat.lt_of_lt_of_le valid.2 kn
    have fit (v : Nat) : Fits a.length (varPoly n v) := by rw [al]; exact fits_variable _ _
    simp only [gateValuePoly,eval_append,odd_add,select_eval]
    rw [const_eval_odd al,var_eval_odd al hi,var_eval_odd al hj,
      eval_mul (fit i) (fit j),odd_mul,var_eval_odd al hi,var_eval_odd al hj]
    simp only [Bool.and_true]
    exact bool_xor_gate_binary f _ _

theorem gate_equation_eval {n out : Nat} {g : Gate} {a : Bits} (al : a.length=n)
    (valid : g.valid out) (on : out<n) :
    odd (eval a (gateEquation n out g))=Bool.xor (value a out) (g.eval (value a)) := by
  rw [gateEquation,odd_reduce,eval_append,odd_add,var_eval_odd al on,
    gate_value_eval al valid (Nat.le_of_lt on)]

theorem gate_equation_zero_iff {n out : Nat} {g : Gate} {a : Bits} (al : a.length=n)
    (valid : g.valid out) (on : out<n) :
    odd (eval a (gateEquation n out g))=false ↔ value a out=g.eval (value a) := by
  rw [gate_equation_eval al valid on]
  cases value a out <;> cases g.eval (value a) <;> decide

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
