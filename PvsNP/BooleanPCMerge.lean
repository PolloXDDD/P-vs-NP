import PvsNP.BooleanPCMultiply

/-! Asymmetric branch merging for the normalized Boolean calculus.
If the zero restriction refutes at degree d and the one restriction
at degree d+1, the unrestricted premises refute at degree d+1.
Only the zero branch consumes an additional degree layer. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

def zeroGate (n i : Nat) : Poly := product n (constant n 1) ⟨i,true⟩

theorem zero_gate_cap (n i : Nat) : degreeOK n 1 (zeroGate n i)=true :=
  gate_cap (degree_constant n 0) _

theorem zero_gate_eval {n i : Nat} {a : Bits} (al : a.length=n) (hi : i<n) :
    odd (eval a (zeroGate n i))= !value a i := by
  rw [zeroGate,eval_product_odd (fits_constant n 1) al hi,←al,eval_constant,odd_one]
  change (true && !(value a i==true))= !value a i
  cases value a i <;> rfl

theorem set_when_value {a : Bits} {i : Nat} (hi : i<a.length) (b : Bool)
    (e : value a i=b) : a.set i b=a := by
  have ex : a[i]=b := by simpa [value,List.getElem?_eq_getElem hi] using e
  rw [←ex,List.set_getElem_self]

theorem correct_input_equiv {n d i : Nat} {p : Poly}
    (pc : degreeOK n d p=true) (hi : i<n) :
    Equivalent n (reduce (p++mul (zeroGate n i) (restricted i false p++restricted i true p)))
      (restricted i true p) := by
  have pf := degreeOK_fits pc
  have qc := cap_append (restricted_cap pc i false) (restricted_cap pc i true)
  intro a al
  have gf : Fits a.length (zeroGate n i) := by rw [al]; exact degreeOK_fits (zero_gate_cap n i)
  rw [odd_reduce,eval_append,odd_add,eval_mul gf (al ▸ degreeOK_fits qc),odd_mul,
    zero_gate_eval al hi,eval_append,odd_add,restricted_eval pf al hi,restricted_eval pf al hi]
  cases e : value a i
  · rw [set_when_value (by omega) false e]
    cases odd (eval a p) <;> cases odd (eval (a.set i true) p) <;> rfl
  · rw [set_when_value (by omega) true e]
    cases odd (eval a p) <;> cases odd (eval (a.set i false) p) <;> rfl

theorem derive_one_restriction {n d i : Nat} {inputs : List Poly} {p : Poly}
    (hi : i<n) (mem : p∈inputs) (pc : degreeOK n d p=true)
    (gate : Derivable n (d+1) inputs (zeroGate n i)) :
    Derivable n (d+1) inputs (restricted i true p) := by
  let q := restricted i false p++restricted i true p
  have qc : degreeOK n d q=true := cap_append (restricted_cap pc i false) (restricted_cap pc i true)
  have unit : ∀ t∈q,t.2=1 := by
    intro t ht
    exact (List.mem_append.mp ht).elim reduce_one reduce_one
  have correction := gate.poly_mul (zero_gate_cap n i) qc unit (by omega : 1+d≤d+1)
  have original : Derivable n (d+1) inputs p := .input mem (cap_mono pc (by omega))
  exact .equiv (.add original correction) (restricted_cap original.cap i true)
    (correct_input_equiv pc hi)

theorem asymmetric_merge {n d i : Nat} {inputs : List Poly} (hi : i<n)
    (premises : ∀ p∈inputs,degreeOK n d p=true)
    (leftRefutation : Derivable n d (restrictedInputs i false inputs) (constant n 1))
    (rightRefutation : Derivable n (d+1) (restrictedInputs i true inputs) (constant n 1)) :
    Derivable n (d+1) inputs (constant n 1) := by
  have gate : Derivable n (d+1) inputs (zeroGate n i) := restricted_lift leftRefutation premises hi
  apply rightRefutation.substitute
  intro q hq _
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact derive_one_restriction hi hp (premises p hp) gate

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
