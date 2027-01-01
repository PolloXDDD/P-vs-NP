import PvsNP.BooleanPCClauseWires

/-! Multiplicative accumulator transport at degree three.
These are actual derivations from wire equations, not assumed
semantic equivalences of circuits. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate)
open ParityProjection (value)

def wireEquality (m i j : Nat) : Poly := reduce (varPoly m i++varPoly m j)

theorem wire_equality_cap (m i j : Nat) : degreeOK m 1 (wireEquality m i j)=true :=
  cap_reduce (cap_append (var_cap m i) (var_cap m j))

theorem wire_equality_eval {m i j : Nat} {a : Bits} (al : a.length=m)
    (hi : i<m) (hj : j<m) :
    odd (eval a (wireEquality m i j))=Bool.xor (value a i) (value a j) := by
  rw [wireEquality,odd_reduce,eval_append,odd_add,var_eval_odd al hi,var_eval_odd al hj]

theorem gate_equation_eval_bounded {m out : Nat} {g : Gate} {a : Bits}
    (al : a.length=m) (valid : g.valid m) (on : out<m) :
    odd (eval a (gateEquation m out g))=Bool.xor (value a out) (g.eval (value a)) := by
  rw [gateEquation,odd_reduce,eval_append,odd_add,var_eval_odd al on,
    gate_value_eval al valid (Nat.le_refl m)]

theorem join_eval {m out i j : Nat} {a : Bits} (al : a.length=m)
    (ho : out<m) (hi : i<m) (hj : j<m) :
    odd (eval a (gateEquation m out (joinGate i j)))=
      Bool.xor (value a out) (value a i && value a j) :=
  gate_equation_eval_bounded al ⟨hi,hj⟩ ho

theorem literal_gate_eval {m out : Nat} {a : Bits} {l : Literal}
    (al : a.length=m) (ho : out<m) (hl : l.index<m) :
    odd (eval a (gateEquation m out (literalGate l)))=
      Bool.xor (value a out) (!(value a l.index==l.positive)) :=
  gate_equation_eval_bounded al hl ho

theorem literal_wire_equality {m d i j : Nat} {inputs : List Poly} {l : Literal}
    (hi : i<m) (hj : j<m) (hl : l.index<m) (d1 : 1≤d)
    (a : Derivable m d inputs (gateEquation m i (literalGate l)))
    (b : Derivable m d inputs (gateEquation m j (literalGate l))) :
    Derivable m d inputs (wireEquality m i j) := by
  apply Derivable.equiv (.add a b) (cap_mono (wire_equality_cap _ _ _) d1)
  intro w wl
  rw [odd_reduce,eval_append,odd_add,literal_gate_eval wl hi hl,literal_gate_eval wl hj hl,
    wire_equality_eval wl hi hj]
  cases value w i <;> cases value w j <;> cases (value w l.index==l.positive) <;> rfl

theorem wire_equality_trans {m d i j k : Nat} {inputs : List Poly}
    (hi : i<m) (hj : j<m) (hk : k<m) (d1 : 1≤d)
    (a : Derivable m d inputs (wireEquality m i j))
    (b : Derivable m d inputs (wireEquality m j k)) :
    Derivable m d inputs (wireEquality m i k) := by
  apply Derivable.equiv (.add a b) (cap_mono (wire_equality_cap _ _ _) d1)
  intro w wl
  rw [odd_reduce,eval_append,odd_add,wire_equality_eval wl hi hj,wire_equality_eval wl hj hk,
    wire_equality_eval wl hi hk]
  cases value w i <;> cases value w j <;> cases value w k <;> rfl

/-- Derive u'=A*v' from u=A*v, u'=u*s, v'=v*t and s=t.
The two literal multipliers and the double multiplication of
the linear difference all stay within degree three. -/
theorem multiplicative_wire_step {m A u v s t u' v' : Nat} {inputs : List Poly}
    (hA : A<m) (hu : u<m) (hv : v<m) (hs : s<m) (ht : t<m)
    (hu' : u'<m) (hv' : v'<m)
    (prior : Derivable m 3 inputs (gateEquation m u (joinGate A v)))
    (left : Derivable m 3 inputs (gateEquation m u' (joinGate u s)))
    (right : Derivable m 3 inputs (gateEquation m v' (joinGate v t)))
    (same : Derivable m 3 inputs (wireEquality m s t)) :
    Derivable m 3 inputs (gateEquation m u' (joinGate A v')) := by
  let p := product m (gateEquation m u (joinGate A v)) ⟨s,false⟩
  let q := product m (gateEquation m v' (joinGate v t)) ⟨A,false⟩
  let base := product m (wireEquality m s t) ⟨A,false⟩
  let z := product m base ⟨v,false⟩
  have pc : degreeOK m 3 p=true := gate_cap (gate_equation_cap _ _ _) _
  have qc : degreeOK m 3 q=true := gate_cap (gate_equation_cap _ _ _) _
  have bc : degreeOK m 2 base=true := gate_cap (wire_equality_cap _ _ _) _
  have zc : degreeOK m 3 z=true := gate_cap bc _
  have pd : Derivable m 3 inputs p := .multiply prior hs pc
  have qd : Derivable m 3 inputs q := .multiply right hA qc
  have bd : Derivable m 3 inputs base := .multiply same hA (cap_mono bc (by decide))
  have zd : Derivable m 3 inputs z := .multiply bd hv zc
  apply Derivable.equiv (.add (.add (.add left pd) qd) zd)
    (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  unfold p q z base
  rw [join_eval wl hu' hu hs,
    eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl hs,
    join_eval wl hu hA hv,
    eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl hA,
    join_eval wl hv' hv ht,
    eval_product_odd (degreeOK_fits bc) wl hv,
    eval_product_odd (degreeOK_fits (wire_equality_cap _ _ _)) wl hA,
    wire_equality_eval wl hs ht,join_eval wl hu' hA hv']
  change Bool.xor (Bool.xor (Bool.xor (Bool.xor (value w u') (value w u && value w s))
    (Bool.xor (value w u) (value w A && value w v) && !(value w s==false)))
    (Bool.xor (value w v') (value w v && value w t) && !(value w A==false)))
    ((Bool.xor (value w s) (value w t) && !(value w A==false)) && !(value w v==false))=_
  cases value w A <;> cases value w u <;> cases value w v <;>
    cases value w s <;> cases value w t <;> cases value w u' <;> cases value w v' <;> rfl

theorem wire_equality_refl {m d i : Nat} {inputs : List Poly} (hi : i<m) :
    Derivable m (d+1) inputs (wireEquality m i i) := by
  apply Derivable.equiv .zero (cap_mono (wire_equality_cap _ _ _) (by omega))
  intro a al
  rw [wire_equality_eval al hi hi]
  cases value a i <;> rfl

theorem wire_equality_symm {m d i j : Nat} {inputs : List Poly}
    (hi : i<m) (hj : j<m) (d1 : 1≤d)
    (h : Derivable m d inputs (wireEquality m i j)) :
    Derivable m d inputs (wireEquality m j i) := by
  apply Derivable.equiv h (cap_mono (wire_equality_cap _ _ _) d1)
  intro a al
  rw [wire_equality_eval al hi hj,wire_equality_eval al hj hi]
  cases value a i <;> cases value a j <;> rfl

theorem equal_wire_step {m u v s t u' v' : Nat} {inputs : List Poly}
    (hu : u<m) (hv : v<m) (hs : s<m) (ht : t<m) (hu' : u'<m) (hv' : v'<m)
    (prior : Derivable m 3 inputs (wireEquality m u v))
    (left : Derivable m 3 inputs (gateEquation m u' (joinGate u s)))
    (right : Derivable m 3 inputs (gateEquation m v' (joinGate v t)))
    (same : Derivable m 3 inputs (wireEquality m s t)) :
    Derivable m 3 inputs (wireEquality m u' v') := by
  let p := product m (wireEquality m u v) ⟨s,false⟩
  let q := product m (wireEquality m s t) ⟨v,false⟩
  have pd : Derivable m 3 inputs p :=
    .multiply prior hs (cap_mono (gate_cap (wire_equality_cap _ _ _) _) (by decide))
  have qd : Derivable m 3 inputs q :=
    .multiply same hv (cap_mono (gate_cap (wire_equality_cap _ _ _) _) (by decide))
  apply Derivable.equiv (.add (.add (.add left right) pd) qd)
    (cap_mono (wire_equality_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  unfold p q
  rw [join_eval wl hu' hu hs,join_eval wl hv' hv ht,
    eval_product_odd (degreeOK_fits (wire_equality_cap _ _ _)) wl hs,
    eval_product_odd (degreeOK_fits (wire_equality_cap _ _ _)) wl hv,
    wire_equality_eval wl hu hv,wire_equality_eval wl hs ht,wire_equality_eval wl hu' hv']
  change Bool.xor (Bool.xor (Bool.xor (Bool.xor (value w u') (value w u && value w s))
    (Bool.xor (value w v') (value w v && value w t)))
    (Bool.xor (value w u) (value w v) && !(value w s==false)))
    (Bool.xor (value w s) (value w t) && !(value w v==false))=_
  cases value w u <;> cases value w v <;> cases value w s <;>
    cases value w t <;> cases value w u' <;> cases value w v' <;> rfl

theorem constant_gate_bit {m d out : Nat} {inputs : List Poly} {b : Bool}
    (ho : out<m) (d1 : 1≤d)
    (h : Derivable m d inputs (gateEquation m out (.constant b))) :
    Derivable m d inputs (bitEquation m out b) := by
  apply Derivable.equiv h (cap_mono (bit_equation_cap _ _ _) d1)
  intro a al
  rw [gate_equation_eval_bounded (g := .constant b) al trivial ho,bit_equation_eval al ho]
  rfl

theorem equal_bits_same_value {m d i j : Nat} {inputs : List Poly} {b : Bool}
    (hi : i<m) (hj : j<m) (d1 : 1≤d)
    (a : Derivable m d inputs (bitEquation m i b))
    (c : Derivable m d inputs (bitEquation m j b)) :
    Derivable m d inputs (wireEquality m i j) := by
  apply Derivable.equiv (.add a c) (cap_mono (wire_equality_cap _ _ _) d1)
  intro w wl
  rw [odd_reduce,eval_append,odd_add,bit_equation_eval wl hi,bit_equation_eval wl hj,
    wire_equality_eval wl hi hj]
  cases value w i <;> cases value w j <;> cases b <;> rfl

theorem transport_bit {m d i j : Nat} {inputs : List Poly} {b : Bool}
    (hi : i<m) (hj : j<m) (d1 : 1≤d)
    (eq : Derivable m d inputs (wireEquality m i j))
    (bit : Derivable m d inputs (bitEquation m i b)) :
    Derivable m d inputs (bitEquation m j b) := by
  apply Derivable.equiv (.add eq bit) (cap_mono (bit_equation_cap _ _ _) d1)
  intro w wl
  rw [odd_reduce,eval_append,odd_add,wire_equality_eval wl hi hj,bit_equation_eval wl hi,
    bit_equation_eval wl hj]
  cases value w i <;> cases value w j <;> cases b <;> rfl

theorem multiply_by_true_wire {m A v : Nat} {inputs : List Poly}
    (hA : A<m) (hv : v<m) (h : Derivable m 3 inputs (bitEquation m v true)) :
    Derivable m 3 inputs (gateEquation m A (joinGate A v)) := by
  have p : Derivable m 3 inputs (product m (bitEquation m v true) ⟨A,false⟩) :=
    .multiply h hA (cap_mono (gate_cap (bit_equation_cap _ _ _) _) (by decide))
  apply Derivable.equiv p (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  rw [eval_product_odd (degreeOK_fits (bit_equation_cap _ _ _)) wl hA,
    bit_equation_eval wl hv,join_eval wl hA hA hv]
  change (Bool.xor (value w v) true && !(value w A==false))=_
  cases value w v <;> cases value w A <;> rfl

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
