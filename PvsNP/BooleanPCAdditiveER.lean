import PvsNP.BooleanPCCircuitSubstitution

/-! The whole-row pullback improves the multiplicative tradeoff to
an additive bound in proof width and nonlinear record count. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints)
open ParityProjection (value)

theorem circuit_sub_original_row {n m start d : Nat} {gs : List Gate} {c : Clause}
    (ns : n≤start) (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (bd : ∀ l∈c,l.index<n) (pc : degreeOK m (d+1) (reduce (clauseFalse m c))=true) :
    Equivalent n (reduce (clauseFalse n c)) (circuitSub n m start gs (reduce (clauseFalse m c))) := by
  intro a al
  have bm : ∀ l∈c,l.index<m := fun l hl => Nat.lt_of_lt_of_le (bd l hl) (by omega)
  rw [reduced_false_eval al bd,circuit_sub_eval pc al wf sm,
    reduced_false_eval (lifted_run_length _ _ _ _ _) bm]
  have eq : clauseSat (liftedRun n m start gs a) c=clauseSat a c :=
    clause_agree (fun _ hi => lifted_run_identity al ns sm hi) bd
  simp [ResolutionProof.falseVal,eq]

theorem circuit_sub_gate_row {n m start d : Nat} {gs : List Gate} {c : Clause}
    (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (hc : c∈constraints start gs) (pc : degreeOK m (d+1) (reduce (clauseFalse m c))=true) :
    Equivalent n [] (circuitSub n m start gs (reduce (clauseFalse m c))) := by
  intro a al
  rw [circuit_sub_eval pc al wf sm]
  have z := (polynomial_inputs_model (lifted_run_length n m start gs a)
    (constraints_bounded wf sm)).mpr (lifted_run_model wf sm)
  exact (z _ (List.mem_map.mpr ⟨c,hc,rfl⟩)).symm

theorem circuit_sub_one {n m start : Nat} {gs : List Gate}
    (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    Equivalent n (circuitSub n m start gs (constant m 1)) (constant n 1) := by
  intro a al
  rw [circuit_sub_eval (degree_constant m 1) al wf sm,
    const_eval_odd (lifted_run_length _ _ _ _ _),const_eval_odd al]

/-- Removing an actual ordered extension by whole-row substitution
uses degree D+2t+1, with D positive and t the charged gate count. -/
theorem additive_extension_elimination {n m start d : Nat} {f : Formula}
    {gs : List Gate}
    (ns : n≤start) (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (bd : BooleanPolynomial.Bounded n f)
    (scope : ∀ c∈f,clauseWidth c≤(d+1)+2*nonlinearCount gs+1)
    (h : Derivable m (d+1) (polynomialInputs m (f++constraints start gs)) (constant m 1)) :
    Derivable n ((d+1)+2*nonlinearCount gs+1) (polynomialInputs n f) (constant n 1) := by
  have le : d+1+nonlinearCount gs≤(d+1)+2*nonlinearCount gs+1 := by omega
  have sim := h.substituteCircuit (n := n) (original := polynomialInputs n f) wf sm (by
    intro q hq qc
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hc with orig|extra
    · have mem : reduce (clauseFalse n c)∈polynomialInputs n f := List.mem_map.mpr ⟨c,orig,rfl⟩
      have old := Derivable.input mem (polynomial_inputs_cap bd scope _ mem)
      exact .equiv old (cap_mono (circuit_sub_cap qc) le)
        (circuit_sub_original_row ns wf sm (bd c orig) qc)
    · exact .equiv .zero (cap_mono (circuit_sub_cap qc) le)
        (circuit_sub_gate_row wf sm extra qc))
  exact .equiv sim (degree_constant _ _) (circuit_sub_one wf sm)

theorem er_additive_derivation {n W : Nat} {f : Formula}
    {p : ExtendedResolution.Certificate}
    (wp : 0<W) (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (scope : ∀ c∈f,clauseWidth c≤2*W+2*nonlinearCount p.gates+1)
    (checked : ExtendedResolution.verify f p=true) (width : ERWidth f p W) :
    Derivable n (2*W+2*nonlinearCount p.gates+1) (polynomialInputs n f) (constant n 1) := by
  obtain ⟨valid,_⟩ := ExtendedResolution.verify_exact.mp checked
  let start := (formulaCode f).length
  let m := start+p.records.length
  have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
  have plen : p.gates.length=p.records.length := by simp [ExtendedResolution.Certificate.gates]
  have sm : start+p.gates.length≤m := by rw [plen]; exact Nat.le_refl _
  have eq : 2*W-1+1=2*W := by omega
  have h := er_width_derivation checked width
  have h' : Derivable m (2*W-1+1)
      (polynomialInputs m (f++constraints start p.gates)) (constant m 1) := by rw [eq]; exact h
  have s : ∀ c∈f,clauseWidth c≤(2*W-1+1)+2*nonlinearCount p.gates+1 := by
    rw [eq]; exact scope
  have elim := additive_extension_elimination ns wf sm bd s h'
  rw [eq] at elim
  exact elim

theorem er_additive_width_obstruction {n W r : Nat} {f : Formula}
    (wp : 0<W) (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (ex : BoundaryExpansion n f r 1 2) (rp : 0<r) (p : ExtendedResolution.Certificate)
    (scope : ∀ c∈f,clauseWidth c≤2*W+2*nonlinearCount p.gates+1)
    (budget : 4*(2*W+2*nonlinearCount p.gates+2)≤r)
    (width : ERWidth f p W) :
    ExtendedResolution.verify f p=false := by
  cases e : ExtendedResolution.verify f p
  · rfl
  · have yes := derivable_refutation_detect bd scope (er_additive_derivation wp bd ns scope e width)
    have no := expansion_detect_false (d := 2*W+2*nonlinearCount p.gates+1)
      ex (by decide) rp (by omega)
    rw [no] at yes
    contradiction

/-- On one fixed hard formula, the sum of the observed resolution
width and actual nonlinear gate records must exceed K. -/
theorem width_three_er_additive_barrier {n K : Nat} (n7 : 7≤n)
    (large : radiusConstant*(4*(2*K+2))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedResolution.Certificate,ExtendedResolution.verify f p=true →
        ∀ W,0<W→ERWidth f p W → K<W+nonlinearCount p.gates := by
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 large
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p ok W wp w
  by_cases e : K<W+nonlinearCount p.gates
  · exact e
  · have scope : ∀ c∈f,clauseWidth c≤2*W+2*nonlinearCount p.gates+1 :=
      fun c hc => Nat.le_trans (scope_width_three width c hc) (by omega)
    have no := er_additive_width_obstruction wp bd ns ex (by omega) p scope (by omega) w
    rw [no] at ok
    contradiction

/-- The additive budget also sharpens the earlier actual degree-three
extended polynomial-calculus gate-count barrier. -/
theorem extended_pc_additive_derivation {n : Nat} {f : Formula} {p : ExtendedPC.Certificate}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (width : ∀ c∈f,c.length≤3) (ok : ExtendedPC.verify f p=true) :
    Derivable n (4+2*nonlinearCount p.gates) (polynomialInputs n f) (constant n 1) := by
  obtain ⟨valid,check⟩ := Bool.and_eq_true_iff.mp ok
  let start := (formulaCode f).length
  let m := start+p.records.length
  let F := f++constraints start p.gates
  have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
  have plen : p.gates.length=p.records.length := by simp [ExtendedPC.Certificate.gates]
  have sm : start+p.gates.length≤m := by rw [plen]; exact Nat.le_refl _
  have fm := extension_cnf_bounded (fun c hc l hl => Nat.lt_of_lt_of_le (bd c hc l hl) ns) wf sm
  have scope : ∀ c∈f,clauseWidth c≤3 := fun c hc => Nat.le_trans (scope_le_width c) (width c hc)
  have sourceScope : ∀ c∈F,(InterfaceTable.clauseScope c).length≤3 := by
    intro c hc
    exact (List.mem_append.mp hc).elim (scope c) (constraints_scope_le_three _ _ c)
  obtain ⟨rows,_,trace⟩ := checked_refuting_trace check
  have h := trace.derive (polynomial_inputs_cap fm sourceScope)
  have dst : ∀ c∈f,clauseWidth c≤(2+1)+2*nonlinearCount p.gates+1 :=
    fun c hc => Nat.le_trans (scope c hc) (by omega)
  have sim := additive_extension_elimination ns wf sm bd dst h
  have e : (2+1)+2*nonlinearCount p.gates+1=4+2*nonlinearCount p.gates := by omega
  rw [e] at sim
  exact sim

theorem width_three_pc_additive_count_barrier {n k : Nat} (n7 : 7≤n)
    (large : radiusConstant*(4*(2*k+3))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedPC.Certificate,ExtendedPC.verify f p=true →
        k≤nonlinearCount p.gates := by
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 large
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p ok
  by_cases e : k≤nonlinearCount p.gates
  · exact e
  · have sim := extended_pc_additive_derivation bd ns
      (fun c hc => Nat.le_of_eq (width c hc)) ok
    have scope : ∀ c∈f,clauseWidth c≤4+2*nonlinearCount p.gates :=
      fun c hc => Nat.le_trans (scope_width_three width c hc) (by omega)
    have yes := derivable_refutation_detect bd scope sim
    have no := expansion_detect_false (d := 4+2*nonlinearCount p.gates)
      ex (by decide) (by omega) (by omega)
    rw [no] at yes
    contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
