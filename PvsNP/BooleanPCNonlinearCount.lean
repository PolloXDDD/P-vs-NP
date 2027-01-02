import PvsNP.BooleanPCGatePullback

/-! Actual nonlinear-gate count obstruction. The backward substitution
representation is independent of the conservative forward profile,
which can double a degree bound at each shared nonlinear gate. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints Model)
open ParityProjection (value)

def chargedWires (n m start : Nat) (gs : List Gate) (i : Nat) : Poly :=
  if i<m then polySub n (varPoly n) (pullback m start gs (varPoly m i)) else []

theorem charged_wires_cap (n m start : Nat) (gs : List Gate) (i : Nat) :
    degreeOK n (1+nonlinearCount gs) (chargedWires n m start gs i)=true := by
  unfold chargedWires
  split
  · have pc := pullback_cap (start := start) (d := 0) (var_cap m i) gs
    simpa using poly_sub_cap (var_cap n) pc
  · rfl

theorem charged_wires_eval {n m start i : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (wf : WellFormed start gs) (bound : start+gs.length≤m) (hi : i<m) :
    odd (eval a (chargedWires n m start gs i))=
      PvsNP.CircuitCNF.run start (value (wireBits (varPoly n) a 0 m)) gs i := by
  let b := wireBits (varPoly n) a 0 m
  have bl : b.length=m := wire_bits_length _ _ _ _
  have pc := pullback_cap (start := start) (d := 0) (var_cap m i) gs
  unfold chargedWires
  rw [ite_eq_left hi,poly_sub_eval (var_cap n) al (degreeOK_fits pc)]
  change odd (eval b (pullback m start gs (varPoly m i)))=_
  rw [pullback_eval (var_cap m i) bl wf bound,
    var_eval_odd ((run_bits_length start b gs).trans bl) hi]
  exact congrFun (run_bits_value (show start+gs.length≤b.length by omega)) i

theorem charged_wires_identity {n m start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (ns : n≤start) (wf : WellFormed start gs)
    (sm : start+gs.length≤m) {i : Nat} (hi : i<n) :
    odd (eval a (chargedWires n m start gs i))=value a i := by
  rw [charged_wires_eval al wf sm (by omega),PvsNP.CircuitCNF.run_before _ _ _ _ (by omega),
    wire_bits_value _ _ _ _ _ (by omega),Nat.zero_add,var_eval_odd al hi]

theorem charged_wires_model {n m start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    Model (value (wireBits (chargedWires n m start gs) a 0 m)) (constraints start gs) := by
  have mod := PvsNP.CircuitCNF.run_models start (value (wireBits (varPoly n) a 0 m)) gs wf
  intro c hc
  obtain ⟨l,hl,yes⟩ := mod c hc
  have lt := constraints_bounded wf sm c hc l hl
  refine ⟨l,hl,?_⟩
  rw [wire_bits_value _ _ _ _ _ lt,Nat.zero_add,charged_wires_eval al wf sm lt]
  exact yes

/-- A bound on the actual number of nonlinear extension gates
supplies the semantic degree cap, irrespective of the number of
affine gates and of circuit sharing. -/
theorem charged_extension_obstruction {n k r : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (width : ∀ c∈f,c.length≤3) (kp : 0<k)
    (ex : BoundaryExpansion n f r 1 2) (rp : 0<r)
    (budget : 4*(4*k+1)≤r) (p : ExtendedPC.Certificate)
    (charge : 1+nonlinearCount p.gates≤k) :
    ExtendedPC.verify f p=false := by
  cases e : ExtendedPC.verify f p
  · rfl
  · obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp e
    let start := (formulaCode f).length
    let m := start+p.records.length
    have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
    have plen : p.gates.length=p.records.length := by simp [ExtendedPC.Certificate.gates]
    have sm : start+p.gates.length≤m := by rw [plen]; exact Nat.le_refl _
    have bad := extended_three_semantic_obstruction (w := chargedWires n m start p.gates)
      bd ns width kp ex rp budget p
      (fun i => cap_mono (charged_wires_cap n m start p.gates i) charge)
      (fun _ al _ hi => charged_wires_identity al ns wf sm hi)
      (fun _ al => charged_wires_model al wf sm)
    rw [e] at bad
    contradiction

theorem width_three_nonlinear_count_barrier {n k : Nat} (n7 : 7≤n) (kp : 0<k)
    (large : radiusConstant*(4*(4*k+1))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedPC.Certificate,ExtendedPC.verify f p=true →
        k≤nonlinearCount p.gates := by
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 large
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p ok
  by_cases h : k≤nonlinearCount p.gates
  · exact h
  · have bad := charged_extension_obstruction bd ns (fun c hc => Nat.le_of_eq (width c hc))
      kp ex (by omega) (Nat.le_refl _) p (by omega)
    rw [bad] at ok
    contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
