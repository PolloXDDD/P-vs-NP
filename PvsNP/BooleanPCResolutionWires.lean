import PvsNP.BooleanPCExtensionPinnedSize

/-! A local resolution inference on named falsity wires. The
derivation uses only normalized addition, literal multiplication
and Boolean quotient equivalence, with degree at most three. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate)
open ParityProjection (value)

def posParentGate (x a : Nat) : Gate := .binary x a (fun v u => !v && u)
def negParentGate (x b : Nat) : Gate := .binary x b (· && ·)
def joinGate (a b : Nat) : Gate := .binary a b (· && ·)

theorem Derivable.gate_zero_value {m d out : Nat} {g : Gate} {inputs : List Poly}
    (valid : g.valid out) (on : out<m) (d2 : 2≤d)
    (gate : Derivable m d inputs (gateEquation m out g))
    (unit : Derivable m d inputs (bitEquation m out false)) :
    Derivable m d inputs (gateValuePoly m g) := by
  apply Derivable.equiv (.add gate unit) (cap_mono (gate_value_cap _ _) d2)
  intro w wl
  rw [odd_reduce,eval_append,odd_add,gate_equation_eval wl valid on,
    bit_equation_eval wl on,gate_value_eval wl valid (Nat.le_of_lt on)]
  cases value w out <;> cases g.eval (value w) <;> rfl

theorem Derivable.gate_zero_output {m d out : Nat} {g : Gate} {inputs : List Poly}
    (valid : g.valid out) (on : out<m) (d1 : 1≤d)
    (gate : Derivable m d inputs (gateEquation m out g))
    (zeroVal : Derivable m d inputs (gateValuePoly m g)) :
    Derivable m d inputs (bitEquation m out false) := by
  apply Derivable.equiv (.add gate zeroVal) (cap_mono (bit_equation_cap _ _ _) d1)
  intro w wl
  rw [odd_reduce,eval_append,odd_add,gate_equation_eval wl valid on,
    bit_equation_eval wl on,gate_value_eval wl valid (Nat.le_of_lt on)]
  cases value w out <;> cases g.eval (value w) <;> rfl

theorem resolve_gate_values {m x a b p n r : Nat} {inputs : List Poly}
    (pv : (posParentGate x a).valid p) (nv : (negParentGate x b).valid n)
    (rv : (joinGate a b).valid r) (pm : p<m) (nm : n<m) (rm : r<m)
    (posZero : Derivable m 3 inputs (gateValuePoly m (posParentGate x a)))
    (negZero : Derivable m 3 inputs (gateValuePoly m (negParentGate x b))) :
    Derivable m 3 inputs (gateValuePoly m (joinGate a b)) := by
  have am : a<m := Nat.lt_trans pv.2 pm
  have bm : b<m := Nat.lt_trans nv.2 nm
  let u := product m (gateValuePoly m (posParentGate x a)) ⟨b,false⟩
  let v := product m (gateValuePoly m (negParentGate x b)) ⟨a,false⟩
  have up : Derivable m 3 inputs u :=
    .multiply posZero bm (gate_cap (gate_value_cap m _) _)
  have vp : Derivable m 3 inputs v :=
    .multiply negZero am (gate_cap (gate_value_cap m _) _)
  apply Derivable.equiv (.add up vp) (cap_mono (gate_value_cap m _) (by decide))
  intro w wl
  change odd (eval w (reduce (u++v)))=_
  rw [odd_reduce,eval_append,odd_add]
  unfold u v
  rw [eval_product_odd (degreeOK_fits (gate_value_cap m _)) wl bm,
    eval_product_odd (degreeOK_fits (gate_value_cap m _)) wl am,
    gate_value_eval wl pv (Nat.le_of_lt pm),gate_value_eval wl nv (Nat.le_of_lt nm),
    gate_value_eval wl rv (Nat.le_of_lt rm)]
  change Bool.xor ((!value w x && value w a) && !(value w b==false))
    ((value w x && value w b) && !(value w a==false))=(value w a && value w b)
  cases value w x <;> cases value w a <;> cases value w b <;> rfl

/-- Given parent falsity bits already proved zero and three actual
local gate definitions, the resolvent falsity bit is derivable. -/
theorem resolve_on_wires {m x a b p n r : Nat} {inputs : List Poly}
    (pv : (posParentGate x a).valid p) (nv : (negParentGate x b).valid n)
    (rv : (joinGate a b).valid r) (pm : p<m) (nm : n<m) (rm : r<m)
    (ep : Derivable m 3 inputs (gateEquation m p (posParentGate x a)))
    (en : Derivable m 3 inputs (gateEquation m n (negParentGate x b)))
    (er : Derivable m 3 inputs (gateEquation m r (joinGate a b)))
    (hp : Derivable m 3 inputs (bitEquation m p false))
    (hn : Derivable m 3 inputs (bitEquation m n false)) :
    Derivable m 3 inputs (bitEquation m r false) := by
  have pp := ep.gate_zero_value pv pm (by decide) hp
  have np := en.gate_zero_value nv nm (by decide) hn
  exact er.gate_zero_output rv rm (by decide) (resolve_gate_values pv nv rv pm nm rm pp np)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
