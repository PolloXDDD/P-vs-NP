import PvsNP.BooleanPCNonlinearDepth

/-! The additive count bound actually holds for the normalized forward
wire representation, not only for the backward representation used
to eliminate extensions. Uniqueness of Boolean polynomial coefficients
transfers the bound without requiring equal list order. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed)
open ParityProjection (value)

theorem normal_degree_transfer {n d : Nat} {p q : Poly}
    (normal : NormalRow p) (pf : Fits n p) (qc : degreeOK n d q=true)
    (eq : Equivalent n p q) :
    degreeOK n d p=true := by
  apply degreeOK_iff.mpr
  refine ⟨pf,?_⟩
  intro t ht
  have coeff := equivalent_coeff pf (degreeOK_fits qc) eq t.1 (pf t ht)
  rw [coefficient_unique normal.1 ht,normal.2 t ht,odd_one] at coeff
  apply Classical.byContradiction
  intro no
  have absent : ∀ u∈q,u.1≠t.1 := by
    intro u hu e
    have w := (degreeOK_iff.mp qc).2 u hu
    rw [e] at w
    exact no w
  rw [coefficient_absent absent,odd_zero] at coeff
  contradiction

theorem gate_wire_normal (n : Nat) (w : Nat→Poly) (g : Gate) :
    NormalRow (gateWirePoly n w g) := by
  cases g with
  | constant b => cases b <;> simp [gateWirePoly,selectPoly,constant,NormalRow,Unique]
  | unary i f => exact normal_reduce _
  | binary i j f => exact normal_reduce _

theorem wire_network_normal {n start : Nat} {w : Nat→Poly}
    (norm : ∀ i,NormalRow (w i)) (gs : List Gate) (i : Nat) :
    NormalRow (wireNetwork n start w gs i) := by
  induction gs generalizing start w with
  | nil => exact norm i
  | cons g gs ih =>
    apply ih
    intro j
    by_cases e : j=start
    · simpa [replaceWire,e] using gate_wire_normal n w g
    · simpa [replaceWire,e] using norm j

theorem var_normal (n i : Nat) : NormalRow (varPoly n i) := by
  simp [NormalRow,Unique,varPoly]

theorem forward_backward_wire {n start : Nat} {gs : List Gate}
    (wf : WellFormed start gs) {i : Nat} (hi : i<start+gs.length) :
    Equivalent n (wireNetwork n start (varPoly n) gs i)
      (chargedWires n (start+gs.length) start gs i) := by
  intro a al
  have e := congrFun (wire_network_eval (var_cap n) al gs (start := start)) i
  rw [e,charged_wires_eval al wf (Nat.le_refl _) hi]
  apply PvsNP.CircuitCNF.run_agree _ _ _ _ wf _ i hi
  intro j hj
  rw [wire_bits_value _ _ _ _ _ (by omega),Nat.zero_add]

theorem forward_wire_count_cap {n start : Nat} {gs : List Gate}
    (wf : WellFormed start gs) (i : Nat) :
    degreeOK n (1+nonlinearCount gs) (wireNetwork n start (varPoly n) gs i)=true := by
  by_cases hi : i<start+gs.length
  · apply normal_degree_transfer (wire_network_normal (var_normal n) gs i)
      (degreeOK_fits (wire_network_cap (var_cap n) gs i))
      (charged_wires_cap n (start+gs.length) start gs i) (forward_backward_wire wf hi)
  · rw [wire_network_outside n start (varPoly n) gs i (Or.inr (by omega))]
    exact cap_mono (var_cap n i) (by omega)

/-- The two resource restrictions can be imposed on the same hard
formula, not merely on two unrelated existential families. -/
theorem width_three_joint_nonlinear_barrier {n k h : Nat} (n7 : 7≤n)
    (hk : 2^h≤k) (large : radiusConstant*(4*(4*k+1))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedPC.Certificate,ExtendedPC.verify f p=true →
        k≤nonlinearCount p.gates ∧
        ∃ i,(formulaCode f).length≤i ∧ i<(formulaCode f).length+p.gates.length ∧
          h<depthNetwork (formulaCode f).length (fun _ => 0) p.gates i := by
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 large
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  have kp : 0<k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p ok
  constructor
  · by_cases e : k≤nonlinearCount p.gates
    · exact e
    · have bad := charged_extension_obstruction bd ns (fun c hc => Nat.le_of_eq (width c hc))
        kp ex (by omega) (Nat.le_refl _) p (by omega)
      rw [bad] at ok
      contradiction
  · apply Classical.byContradiction
    intro no
    have depth : ∀ i,depthNetwork (formulaCode f).length (fun _ => 0) p.gates i≤h := by
      intro i
      by_cases inside : (formulaCode f).length≤i ∧ i<(formulaCode f).length+p.gates.length
      · by_cases e : depthNetwork (formulaCode f).length (fun _ => 0) p.gates i≤h
        · exact e
        · exact False.elim (no ⟨i,inside.1,inside.2,by omega⟩)
      · have outside : i<(formulaCode f).length ∨ (formulaCode f).length+p.gates.length≤i := by omega
        rw [depth_network_outside _ _ _ _ outside]
        exact Nat.zero_le _
    have bad := depth_extension_obstruction bd ns (fun c hc => Nat.le_of_eq (width c hc))
      ex (by omega) (by omega) p depth
    rw [bad] at ok
    contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
