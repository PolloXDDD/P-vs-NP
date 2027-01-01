import PvsNP.BooleanPCClauseTransport

/-! Local steps for deleting a distinguished repeated literal from
a conjunction chain. Square-free multiplication handles repeated
pivot occurrences without increasing degree. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

theorem introduce_factor_wire {m u v s A u' : Nat} {inputs : List Poly}
    (hu : u<m) (hv : v<m) (hs : s<m) (hA : A<m) (hu' : u'<m)
    (prior : Derivable m 3 inputs (wireEquality m u v))
    (step : Derivable m 3 inputs (gateEquation m u' (joinGate u s)))
    (same : Derivable m 3 inputs (wireEquality m s A)) :
    Derivable m 3 inputs (gateEquation m u' (joinGate A v)) := by
  let p := product m (wireEquality m u v) ⟨s,false⟩
  let q := product m (wireEquality m s A) ⟨v,false⟩
  have pd : Derivable m 3 inputs p :=
    .multiply prior hs (cap_mono (gate_cap (wire_equality_cap _ _ _) _) (by decide))
  have qd : Derivable m 3 inputs q :=
    .multiply same hv (cap_mono (gate_cap (wire_equality_cap _ _ _) _) (by decide))
  apply Derivable.equiv (.add (.add step pd) qd) (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  unfold p q
  rw [join_eval wl hu' hu hs,
    eval_product_odd (degreeOK_fits (wire_equality_cap _ _ _)) wl hs,
    eval_product_odd (degreeOK_fits (wire_equality_cap _ _ _)) wl hv,
    wire_equality_eval wl hu hv,wire_equality_eval wl hs hA,join_eval wl hu' hA hv]
  change Bool.xor (Bool.xor (Bool.xor (value w u') (value w u && value w s))
      (Bool.xor (value w u) (value w v) && !(value w s==false)))
      (Bool.xor (value w s) (value w A) && !(value w v==false))=_
  cases value w u <;> cases value w v <;> cases value w s <;>
    cases value w A <;> cases value w u' <;> rfl

theorem repeat_factor_wire {m u v s A u' : Nat} {inputs : List Poly}
    (hu : u<m) (hv : v<m) (hs : s<m) (hA : A<m) (hu' : u'<m)
    (prior : Derivable m 3 inputs (gateEquation m u (joinGate A v)))
    (step : Derivable m 3 inputs (gateEquation m u' (joinGate u s)))
    (same : Derivable m 3 inputs (wireEquality m s A)) :
    Derivable m 3 inputs (gateEquation m u' (joinGate A v)) := by
  let p := product m (gateEquation m u (joinGate A v)) ⟨s,false⟩
  let base := product m (wireEquality m s A) ⟨A,false⟩
  let q := product m base ⟨v,false⟩
  have pd : Derivable m 3 inputs p := .multiply prior hs (gate_cap (gate_equation_cap _ _ _) _)
  have bc : degreeOK m 2 base=true := gate_cap (wire_equality_cap _ _ _) _
  have bd : Derivable m 3 inputs base := .multiply same hA (cap_mono bc (by decide))
  have qd : Derivable m 3 inputs q := .multiply bd hv (gate_cap bc _)
  apply Derivable.equiv (.add (.add step pd) qd) (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  unfold p q base
  rw [join_eval wl hu' hu hs,
    eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl hs,
    join_eval wl hu hA hv,
    eval_product_odd (degreeOK_fits bc) wl hv,
    eval_product_odd (degreeOK_fits (wire_equality_cap _ _ _)) wl hA,
    wire_equality_eval wl hs hA,join_eval wl hu' hA hv]
  change Bool.xor (Bool.xor (Bool.xor (value w u') (value w u && value w s))
      (Bool.xor (value w u) (value w A && value w v) && !(value w s==false)))
      ((Bool.xor (value w s) (value w A) && !(value w A==false)) && !(value w v==false))=_
  cases value w u <;> cases value w v <;> cases value w s <;>
    cases value w A <;> cases value w u' <;> rfl

/-- Replace a named literal-falsity factor in a product by its
actual unary function of the pivot. -/
theorem inline_pivot_factor {m x a p L : Nat} {inputs : List Poly} (sign : Bool)
    (hx : x<m) (ha : a<m) (hp : p<m) (hL : L<m)
    (factor : Derivable m 3 inputs (gateEquation m L (literalGate ⟨x,sign⟩)))
    (parent : Derivable m 3 inputs (gateEquation m p (joinGate L a))) :
    Derivable m 3 inputs (gateEquation m p (.binary x a (fun v u => !(v==sign) && u))) := by
  let q := product m (gateEquation m L (literalGate ⟨x,sign⟩)) ⟨a,false⟩
  have qd : Derivable m 3 inputs q := .multiply factor ha (gate_cap (gate_equation_cap _ _ _) _)
  apply Derivable.equiv (.add parent qd) (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  rw [odd_reduce,eval_append,odd_add,join_eval wl hp hL ha,
    eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl ha,
    literal_gate_eval wl hL hx,gate_equation_eval_bounded (g := .binary x a _) wl ⟨hx,ha⟩ hp]
  change Bool.xor (Bool.xor (value w p) (value w L && value w a))
    (Bool.xor (value w L) (!(value w x==sign)) && !(value w a==false))=
    Bool.xor (value w p) (!(value w x==sign) && value w a)
  cases value w p <;> cases value w L <;> cases value w a <;> cases value w x <;> cases sign <;> rfl

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
