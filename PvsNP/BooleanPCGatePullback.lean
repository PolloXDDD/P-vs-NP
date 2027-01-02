import PvsNP.BooleanPCExtensionDegreeBarrier
import PvsNP.BooleanPCUnitSubstitution

/-! Backward substitution charges a nonlinear gate only once, even
when its output occurs in many monomials or is shared by later gates.
The Boolean derivative removes its output coordinate before the
gate value is multiplied in. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed)
open ParityProjection (value)

def nonlinearCharge : Gate→Nat
  | .binary _ _ f => if quadraticBit f then 1 else 0
  | _ => 0

def nonlinearCount : List Gate→Nat
  | [] => 0
  | g::gs => nonlinearCharge g+nonlinearCount gs

theorem charge_le_one (g : Gate) : nonlinearCharge g≤1 := by
  cases g <;> simp [nonlinearCharge]
  split <;> omega

theorem gate_value_charge_cap (m : Nat) (g : Gate) :
    degreeOK m (1+nonlinearCharge g) (gateValuePoly m g)=true := by
  cases g with
  | constant b => exact select_cap (degree_constant _ _) _
  | unary i f =>
    exact cap_append (select_cap (degree_constant _ _) _) (select_cap (var_cap m i) _)
  | binary i j f =>
    change degreeOK m (1+(if quadraticBit f then 1 else 0))
      (selectPoly (f false false) (constant m 1)++
       selectPoly (Bool.xor (f false false) (f true false)) (varPoly m i)++
       selectPoly (Bool.xor (f false false) (f false true)) (varPoly m j)++
       selectPoly (quadraticBit f) (mul (varPoly m i) (varPoly m j)))=true
    cases e : quadraticBit f
    · simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
      exact cap_append (cap_append (cap_append
        (select_cap (degree_constant m 1) _) (select_cap (var_cap m i) _))
        (select_cap (var_cap m j) _)) (by rfl)
    · change degreeOK m 2 _=true
      exact cap_append (cap_append (cap_append
        (select_cap (degree_constant m 2) _) (select_cap (cap_mono (var_cap m i) (by decide)) _))
        (select_cap (cap_mono (var_cap m j) (by decide)) _))
        (select_cap (mul_cap (var_cap m i) (var_cap m j)) _)

def substituteGate (m j : Nat) (g : Gate) (p : Poly) : Poly :=
  reduce (restrictPoly j false p++mul (booleanDerivative j p) (gateValuePoly m g))

theorem substitute_gate_cap {m d j : Nat} {g : Gate} {p : Poly}
    (pc : degreeOK m (d+1) p=true) :
    degreeOK m (d+1+nonlinearCharge g) (substituteGate m j g p)=true := by
  apply cap_reduce
  apply cap_append (cap_mono (restrict_cap pc j false) (by omega))
  have cap := mul_cap (derivative_cap pc j) (gate_value_charge_cap m g)
  simpa only [Nat.add_assoc] using cap

theorem substitute_gate_eval {m d j : Nat} {g : Gate} {p : Poly} {a : Bits}
    (pc : degreeOK m (d+1) p=true) (al : a.length=m) (hj : j<m) (valid : g.valid j) :
    odd (eval a (substituteGate m j g p))=
      odd (eval (a.set j (g.eval (value a))) p) := by
  have df : Fits m (booleanDerivative j p) := degreeOK_fits (derivative_cap pc j)
  have gf : Fits m (gateValuePoly m g) := degreeOK_fits (gate_value_cap m g)
  rw [substituteGate,odd_reduce,eval_append,odd_add,eval_restrict (degreeOK_fits pc) al hj,
    eval_mul (al ▸ df) (al ▸ gf),odd_mul,derivative_eval (degreeOK_fits pc) al hj,
    gate_value_eval al valid (Nat.le_of_lt hj)]
  cases g.eval (value a) <;> cases odd (eval (a.set j false) p) <;>
    cases odd (eval (a.set j true) p) <;> rfl

def pullback (m start : Nat) (gs : List Gate) (p : Poly) : Poly :=
  match gs with
  | [] => p
  | g::gs => substituteGate m start g (pullback m (start+1) gs p)

theorem pullback_cap {m d start : Nat} {p : Poly} (pc : degreeOK m (d+1) p=true)
    (gs : List Gate) :
    degreeOK m (d+1+nonlinearCount gs) (pullback m start gs p)=true := by
  induction gs generalizing start with
  | nil => exact pc
  | cons g gs ih =>
    have tail := ih (start := start+1)
    have tail' : degreeOK m (d+nonlinearCount gs+1) (pullback m (start+1) gs p)=true := by
      rwa [show d+nonlinearCount gs+1=d+1+nonlinearCount gs by omega]
    have head := substitute_gate_cap (j := start) (g := g) tail'
    change degreeOK m (d+1+(nonlinearCharge g+nonlinearCount gs))
      (substituteGate m start g (pullback m (start+1) gs p))=true
    rwa [show d+1+(nonlinearCharge g+nonlinearCount gs)=
      d+nonlinearCount gs+1+nonlinearCharge g by omega]

def runBits (start : Nat) (a : Bits) : List Gate→Bits
  | [] => a
  | g::gs => runBits (start+1) (a.set start (g.eval (value a))) gs

theorem run_bits_length (start : Nat) (a : Bits) (gs : List Gate) :
    (runBits start a gs).length=a.length := by
  induction gs generalizing start a with
  | nil => rfl
  | cons g gs ih => simp [runBits,ih]

theorem value_set_eq_write {a : Bits} {j : Nat} (hj : j<a.length) (b : Bool) :
    value (a.set j b)=PvsNP.CircuitCNF.write (value a) j b := by
  funext i
  by_cases e : i=j
  · subst i
    simp [PvsNP.CircuitCNF.write,set_value hj]
  · rw [set_other (Ne.symm e)]
    simp [PvsNP.CircuitCNF.write,e]

theorem run_bits_value {start : Nat} {a : Bits} {gs : List Gate}
    (bound : start+gs.length≤a.length) :
    value (runBits start a gs)=PvsNP.CircuitCNF.run start (value a) gs := by
  induction gs generalizing start a with
  | nil => rfl
  | cons g gs ih =>
    have hj : start<a.length := by simp at bound; omega
    have rest : start+1+gs.length≤(a.set start (g.eval (value a))).length := by
      rw [List.length_set]
      simp only [List.length_cons] at bound
      omega
    change value (runBits (start+1) (a.set start (g.eval (value a))) gs)=_
    rw [ih rest,value_set_eq_write hj]
    rfl

theorem pullback_eval {m d start : Nat} {p : Poly} {a : Bits} {gs : List Gate}
    (pc : degreeOK m (d+1) p=true) (al : a.length=m)
    (wf : WellFormed start gs) (bound : start+gs.length≤m) :
    odd (eval a (pullback m start gs p))=odd (eval (runBits start a gs) p) := by
  induction gs generalizing start a with
  | nil => rfl
  | cons g gs ih =>
    have hj : start<m := by simp at bound; omega
    have rest : start+1+gs.length≤m := by simp at bound; omega
    have tail' : degreeOK m (d+nonlinearCount gs+1) (pullback m (start+1) gs p)=true := by
      rw [show d+nonlinearCount gs+1=d+1+nonlinearCount gs by omega]
      exact pullback_cap pc gs
    change odd (eval a (substituteGate m start g (pullback m (start+1) gs p)))=_
    rw [substitute_gate_eval tail' al hj wf.1]
    exact ih (List.length_set.trans al) wf.2 rest

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
