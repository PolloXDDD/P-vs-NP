import PvsNP.BooleanPCERTradeoff

/-! Instead of substituting each source variable independently, pull
back each whole source row. This charges every nonlinear gate once
per row and yields an additive degree budget for proof simulation. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints Model)
open ParityProjection (value)

def circuitSub (n m start : Nat) (gs : List Gate) (p : Poly) : Poly :=
  polySub n (varPoly n) (pullback m start gs p)

def liftedRun (n m start : Nat) (gs : List Gate) (a : Bits) : Bits :=
  runBits start (wireBits (varPoly n) a 0 m) gs

theorem lifted_run_length (n m start : Nat) (gs : List Gate) (a : Bits) :
    (liftedRun n m start gs a).length=m := by
  rw [liftedRun,run_bits_length,wire_bits_length]

theorem circuit_sub_cap {n m start d : Nat} {gs : List Gate} {p : Poly}
    (pc : degreeOK m (d+1) p=true) :
    degreeOK n (d+1+nonlinearCount gs) (circuitSub n m start gs p)=true := by
  simpa [circuitSub] using poly_sub_cap (var_cap n) (pullback_cap (start := start) pc gs)

theorem circuit_sub_eval {n m start d : Nat} {gs : List Gate} {p : Poly} {a : Bits}
    (pc : degreeOK m (d+1) p=true) (al : a.length=n)
    (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    odd (eval a (circuitSub n m start gs p))=odd (eval (liftedRun n m start gs a) p) := by
  rw [circuitSub,poly_sub_eval (var_cap n) al
    (degreeOK_fits (pullback_cap (start := start) pc gs)),
    pullback_eval pc (wire_bits_length _ _ _ _) wf sm]
  rfl

theorem lifted_run_identity {n m start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (ns : n≤start) (sm : start+gs.length≤m) {i : Nat} (hi : i<n) :
    value (liftedRun n m start gs a) i=value a i := by
  unfold liftedRun
  rw [run_bits_value (by rw [wire_bits_length]; exact sm),
    PvsNP.CircuitCNF.run_before _ _ _ _ (by omega),
    wire_bits_value _ _ _ _ _ (by omega),Nat.zero_add,var_eval_odd al hi]

theorem lifted_run_model {n m start : Nat} {gs : List Gate} {a : Bits}
    (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    Model (value (liftedRun n m start gs a)) (constraints start gs) := by
  unfold liftedRun
  rw [run_bits_value (by rw [wire_bits_length]; exact sm)]
  exact PvsNP.CircuitCNF.run_models _ _ _ wf

theorem lifted_run_wire {n m start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (wf : WellFormed start gs) (sm : start+gs.length≤m) {i : Nat} (hi : i<m) :
    value (liftedRun n m start gs a) i=odd (eval a (chargedWires n m start gs i)) := by
  rw [liftedRun,run_bits_value (by rw [wire_bits_length]; exact sm),
    charged_wires_eval al wf sm hi]

theorem circuit_sub_literal_eval {n m start : Nat} {gs : List Gate} {a : Bits}
    {l : Literal} (al : a.length=n) (wf : WellFormed start gs)
    (sm : start+gs.length≤m) (hl : l.index<m) :
    odd (eval a (wireLiteral n (chargedWires n m start gs) l))= !litSat (liftedRun n m start gs a) l := by
  rw [wire_literal_eval (m := m) al hl]
  change (!(value (wireBits (chargedWires n m start gs) a 0 m) l.index==l.positive))=_
  change _= !(value (liftedRun n m start gs a) l.index==l.positive)
  rw [wire_bits_value _ _ _ _ _ hl,Nat.zero_add,lifted_run_wire al wf sm hl]

theorem circuit_sub_zero {n m start : Nat} {gs : List Gate}
    (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    Equivalent n [] (circuitSub n m start gs []) := by
  intro a al
  rw [circuit_sub_eval (d := 0) (by rfl : degreeOK m 1 []=true) al wf sm]
  rfl

theorem circuit_sub_add {n m start d : Nat} {gs : List Gate} {p q : Poly}
    (pc : degreeOK m (d+1) p=true) (qc : degreeOK m (d+1) q=true)
    (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    Equivalent n (reduce (circuitSub n m start gs p++circuitSub n m start gs q))
      (circuitSub n m start gs (reduce (p++q))) := by
  intro a al
  rw [odd_reduce,eval_append,odd_add,circuit_sub_eval pc al wf sm,
    circuit_sub_eval qc al wf sm,circuit_sub_eval (cap_reduce (cap_append pc qc)) al wf sm,
    odd_reduce,eval_append,odd_add]

theorem circuit_sub_mult {n m start d : Nat} {gs : List Gate} {p : Poly} {l : Literal}
    (pc : degreeOK m (d+1) p=true) (hl : l.index<m)
    (mc : degreeOK m (d+1) (product m p l)=true)
    (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    Equivalent n (mul (circuitSub n m start gs p) (wireLiteral n (chargedWires n m start gs) l))
      (circuitSub n m start gs (product m p l)) := by
  intro a al
  have pf : Fits n (circuitSub n m start gs p) := degreeOK_fits (circuit_sub_cap pc)
  have lf : Fits n (wireLiteral n (chargedWires n m start gs) l) :=
    degreeOK_fits (wire_literal_cap (charged_wires_cap n m start gs) l)
  rw [eval_mul (al ▸ pf) (al ▸ lf),odd_mul,circuit_sub_eval pc al wf sm,
    circuit_sub_literal_eval al wf sm hl,circuit_sub_eval mc al wf sm,
    eval_product_odd (degreeOK_fits pc) (lifted_run_length _ _ _ _ _) hl]

/-- Whole-row substitution: positive source degree D=d+1 becomes
D+t; intermediate products need at most D+2t+1. -/
theorem Derivable.substituteCircuit {n m start d : Nat} {gs : List Gate}
    {inputs original : List Poly} {p : Poly}
    (h : Derivable m (d+1) inputs p)
    (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (premises : ∀ q∈inputs,degreeOK m (d+1) q=true →
      Derivable n ((d+1)+2*nonlinearCount gs+1) original (circuitSub n m start gs q)) :
    Derivable n ((d+1)+2*nonlinearCount gs+1) original (circuitSub n m start gs p) := by
  have le : d+1+nonlinearCount gs≤(d+1)+2*nonlinearCount gs+1 := by omega
  induction h with
  | zero =>
    exact .equiv .zero (cap_mono (circuit_sub_cap (by rfl : degreeOK m (d+1) []=true)) le)
      (circuit_sub_zero wf sm)
  | input mem pc => exact premises _ mem pc
  | add hp hq ip iq =>
    exact .equiv (.add ip iq)
      (cap_mono (circuit_sub_cap (cap_reduce (cap_append hp.cap hq.cap))) le)
      (circuit_sub_add hp.cap hq.cap wf sm)
  | multiply hp hl mc ih =>
    rename_i p l
    have pc := circuit_sub_cap (n := n) (start := start) (gs := gs) hp.cap
    have lc := wire_literal_cap (charged_wires_cap n m start gs) l
    have unit : ∀ t∈wireLiteral n (chargedWires n m start gs) l,t.2=1 :=
      fun _ ht => reduce_one ht
    exact .equiv (ih.poly_mul pc lc unit (by omega))
      (cap_mono (circuit_sub_cap mc) le) (circuit_sub_mult hp.cap hl mc wf sm)
  | equiv hp qc eq ih =>
    apply Derivable.equiv ih (cap_mono (circuit_sub_cap qc) le)
    intro a al
    rw [circuit_sub_eval hp.cap al wf sm,circuit_sub_eval qc al wf sm]
    exact eq _ (lifted_run_length _ _ _ _ _)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
