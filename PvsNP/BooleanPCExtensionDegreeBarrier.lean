import PvsNP.BooleanPCWireDegrees
import PvsNP.ExtendedPCCode

/-! A restricted lower bound for the actual extended degree-three
checker. Extension records may be arbitrary in number, but if
their propagated degree profile is bounded, substitution returns
to the proven extension-free degree barrier. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate Model WellFormed constraints)
open ParityProjection (value)

theorem substituted_gate_clause_zero {m n k start : Nat} {w : Nat→Poly}
    {gs : List Gate}
    (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (cap : ∀ i,degreeOK n k (w i)=true)
    (model : ∀ a : Bits,a.length=n→Model (value (wireBits w a 0 m)) (constraints start gs))
    {c : Clause} (hc : c∈constraints start gs) :
    Equivalent n [] (polySub n w (reduce (clauseFalse m c))) := by
  intro a al
  rw [poly_sub_eval cap al (fits_reduce (fits_clause_false m c))]
  have z := (polynomial_inputs_model (wire_bits_length w a 0 m)
    (constraints_bounded wf sm)).mpr (model a al)
  exact (z _ (List.mem_map.mpr ⟨c,hc,rfl⟩)).symm

/-- The same elimination works for actual gate-CNF premises used
by the numbered ExtendedPC certificate, not merely gate equations. -/
theorem augmented_extension_elimination {m n k d start : Nat} {w : Nat→Poly}
    {f : Formula} {gs : List Gate}
    (wf : WellFormed start gs) (sm : start+gs.length≤m) (nm : n≤m)
    (bd : BooleanPolynomial.Bounded n f)
    (scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤k*(d+1))
    (cap : ∀ i,degreeOK n k (w i)=true)
    (identity : ∀ a : Bits,a.length=n→∀ i<n,odd (eval a (w i))=value a i)
    (model : ∀ a : Bits,a.length=n→Model (value (wireBits w a 0 m)) (constraints start gs))
    (h : Derivable m d (polynomialInputs m (f++constraints start gs)) (constant m 1)) :
    Derivable n (k*(d+1)) (polynomialInputs n f) (constant n 1) := by
  have le : k*d≤k*(d+1) := Nat.mul_le_mul_left k (by omega)
  have sim := h.substituteWires (n := n) (w := w) (k := k) (original := polynomialInputs n f) cap (by
    intro q hq qc
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hc with orig|extra
    · have mem : reduce (clauseFalse n c)∈polynomialInputs n f := List.mem_map.mpr ⟨c,orig,rfl⟩
      have old := Derivable.input (n := n) (d := k*(d+1)) mem
        (polynomial_inputs_cap bd scope _ mem)
      exact .equiv old (cap_mono (poly_sub_cap cap qc) le)
        (original_row_equiv nm cap identity (bd c orig))
    · exact .equiv .zero (cap_mono (poly_sub_cap cap qc) le)
        (substituted_gate_clause_zero wf sm cap model extra))
  exact .equiv sim (degree_constant _ _) (poly_sub_constant cap)

theorem padded_network_model {n m start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    Model (value (wireBits (wireNetwork n start (varPoly n) gs) a 0 m)) (constraints start gs) := by
  have eq := wire_network_eval (var_cap n) al gs (start := start)
  have mod := PvsNP.CircuitCNF.run_models start (fun i => odd (eval a (varPoly n i))) gs wf
  intro c hc
  obtain ⟨l,hl,yes⟩ := mod c hc
  have lt := constraints_bounded wf sm c hc l hl
  refine ⟨l,hl,?_⟩
  rw [wire_bits_value _ _ _ _ _ lt,Nat.zero_add]
  exact (congrFun eq l.index).trans yes

theorem padded_network_identity {n start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (ns : n≤start) {i : Nat} (hi : i<n) :
    odd (eval a (wireNetwork n start (varPoly n) gs i))=value a i := by
  have eq := congrFun (wire_network_eval (var_cap n) al gs (start := start)) i
  rw [PvsNP.CircuitCNF.run_before _ _ _ _ (by omega),var_eval_odd al hi] at eq
  exact eq

theorem semantic_checked_extension {n m start k d : Nat} {f : Formula}
    {gs : List Gate} {ss : List Step} {w : Nat→Poly}
    (ns : n≤start) (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (bd : BooleanPolynomial.Bounded n f)
    (scopeSrc : ∀ c∈f++constraints start gs,(InterfaceTable.clauseScope c).length≤d)
    (scopeDst : ∀ c∈f,(InterfaceTable.clauseScope c).length≤k*(d+1))
    (cap : ∀ i,degreeOK n k (w i)=true)
    (identity : ∀ a : Bits,a.length=n→∀ i<n,odd (eval a (w i))=value a i)
    (model : ∀ a : Bits,a.length=n→Model (value (wireBits w a 0 m)) (constraints start gs))
    (ok : Calculus.verify m d (f++constraints start gs) ss=true) :
    Derivable n (k*(d+1)) (polynomialInputs n f) (constant n 1) := by
  obtain ⟨rows,_,trace⟩ := checked_refuting_trace ok
  have fm := extension_cnf_bounded (fun c hc l hl => Nat.lt_of_lt_of_le (bd c hc l hl) ns) wf sm
  have h := trace.derive (polynomial_inputs_cap fm scopeSrc)
  exact augmented_extension_elimination wf sm (by omega) bd scopeDst cap identity model h

theorem bounded_checked_extension {n m start k d : Nat} {f : Formula}
    {gs : List Gate} {ss : List Step}
    (ns : n≤start) (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (bd : BooleanPolynomial.Bounded n f)
    (scopeSrc : ∀ c∈f++constraints start gs,(InterfaceTable.clauseScope c).length≤d)
    (scopeDst : ∀ c∈f,(InterfaceTable.clauseScope c).length≤k*(d+1))
    (profile : ∀ i,degreeNetwork start (fun _ => 1) gs i≤k)
    (ok : Calculus.verify m d (f++constraints start gs) ss=true) :
    Derivable n (k*(d+1)) (polynomialInputs n f) (constant n 1) := by
  exact semantic_checked_extension (w := wireNetwork n start (varPoly n) gs)
    ns wf sm bd scopeSrc scopeDst
    (fun i => cap_mono (wire_network_cap (var_cap n) gs i) (profile i))
    (fun _ al _ hi => padded_network_identity al ns hi)
    (fun _ al => padded_network_model al wf sm) ok

theorem scope_le_width (c : Clause) : (InterfaceTable.clauseScope c).length≤c.length := by
  have e := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
    (fun x hx => List.mem_eraseDups.mp hx)
  simpa [InterfaceTable.clauseScope] using e

/-- This theorem charges the actual gate records in the existing
checker and permits arbitrary record counts. The lower bound is
on the propagated substitution degree, not on all proof sizes. -/
theorem extended_three_semantic_obstruction {n k r : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (width : ∀ c∈f,c.length≤3) (kp : 0<k)
    (ex : BoundaryExpansion n f r 1 2) (rp : 0<r)
    (budget : 4*(4*k+1)≤r) (p : ExtendedPC.Certificate) {w : Nat→Poly}
    (cap : ∀ i,degreeOK n k (w i)=true)
    (identity : ∀ a : Bits,a.length=n→∀ i<n,odd (eval a (w i))=value a i)
    (model : ∀ a : Bits,a.length=n→Model
      (value (wireBits w a 0 ((formulaCode f).length+p.records.length)))
      (constraints (formulaCode f).length p.gates)) :
    ExtendedPC.verify f p=false := by
  cases e : ExtendedPC.verify f p
  · rfl
  · obtain ⟨valid,ok⟩ := Bool.and_eq_true_iff.mp e
    let start := (formulaCode f).length
    have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
    have len : p.gates.length=p.records.length := by simp [ExtendedPC.Certificate.gates]
    have s : ∀ c∈f,(InterfaceTable.clauseScope c).length≤3 :=
      fun c hc => Nat.le_trans (scope_le_width c) (width c hc)
    have src : ∀ c∈f++constraints start p.gates,(InterfaceTable.clauseScope c).length≤3 := by
      intro c hc
      exact (List.mem_append.mp hc).elim (s c)
        (constraints_scope_le_three _ _ c)
    have dst : ∀ c∈f,(InterfaceTable.clauseScope c).length≤k*(3+1) :=
      fun c hc => Nat.le_trans (s c hc) (by omega)
    have h := semantic_checked_extension (m := start+p.records.length) (d := 3)
      ns wf (by simp [start,len]) bd src dst cap identity model ok
    have yes := derivable_refutation_detect bd dst h
    have no := expansion_detect_false (d := k*(3+1)) ex (by decide) rp (by omega)
    rw [no] at yes
    contradiction

theorem extended_three_profile_obstruction {n k r : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (width : ∀ c∈f,c.length≤3) (kp : 0<k)
    (ex : BoundaryExpansion n f r 1 2) (rp : 0<r)
    (budget : 4*(4*k+1)≤r) (p : ExtendedPC.Certificate)
    (profile : ∀ i,degreeNetwork (formulaCode f).length (fun _ => 1) p.gates i≤k) :
    ExtendedPC.verify f p=false := by
  cases e : ExtendedPC.verify f p
  · rfl
  · obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp e
    have wf : WellFormed (formulaCode f).length p.gates := ExtendedResolution.records_well_formed valid
    have len : p.gates.length=p.records.length := by simp [ExtendedPC.Certificate.gates]
    have no := extended_three_semantic_obstruction (w := wireNetwork n (formulaCode f).length (varPoly n) p.gates)
      bd ns width kp ex rp budget p
      (fun i => cap_mono (wire_network_cap (var_cap n) p.gates i) (profile i))
      (fun _ al _ hi => padded_network_identity al ns hi)
      (fun _ al => padded_network_model al wf (by rw [len]; exact Nat.le_refl _))
    rw [e] at no
    contradiction

/-- An all-size family of width-three contradictions defeats every
accepted proof whose actual gate profile stays at most k whenever
the expansion radius exceeds the substituted degree budget. -/
theorem width_three_extension_profile_barrier {n k : Nat} (n7 : 7≤n) (kp : 0<k)
    (large : radiusConstant*(4*(4*k+1))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedPC.Certificate,
        (∀ i,degreeNetwork (formulaCode f).length (fun _ => 1) p.gates i≤k) →
        ExtendedPC.verify f p=false := by

  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 large
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  exact ⟨f,bd,width,len,unsat,fun p b => extended_three_profile_obstruction bd ns
    (fun c hc => Nat.le_of_eq (width c hc)) kp ex (by omega) (Nat.le_refl _) p b⟩

/-- On the same family a successful actual checker word must
contain an extension wire whose *expanded normalized polynomial*
has a support above k, not just a large conservative profile.
Unused original padding coordinates are set by varPoly n (outside
the n-column mask), which evaluates to the constant one. -/
theorem width_three_extension_semantic_barrier {n k : Nat} (n7 : 7≤n) (kp : 0<k)
    (large : radiusConstant*(4*(4*k+1))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedPC.Certificate,ExtendedPC.verify f p=true →
        ∃ i t,(formulaCode f).length≤i ∧ i<(formulaCode f).length+p.gates.length ∧
          t∈wireNetwork n (formulaCode f).length (varPoly n) p.gates i ∧ k<weight t.1 := by
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 large
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p ok
  let w := wireNetwork n (formulaCode f).length (varPoly n) p.gates
  have fit : ∀ i,Fits n (w i) := fun i => degreeOK_fits (wire_network_cap (var_cap n) p.gates i)
  apply Classical.byContradiction
  intro no
  have cap : ∀ i,degreeOK n k (w i)=true := by
    intro i
    apply degreeOK_iff.mpr
    refine ⟨fit i,?_⟩
    intro t ht
    by_cases le : weight t.1≤k
    · exact le
    · by_cases inside : (formulaCode f).length≤i ∧ i<(formulaCode f).length+p.gates.length
      · exact False.elim (no ⟨i,t,inside.1,inside.2,ht,by omega⟩)
      · have outside : i<(formulaCode f).length ∨ (formulaCode f).length+p.gates.length≤i := by omega
        have eq := wire_network_outside n (formulaCode f).length (varPoly n) p.gates i outside
        have mem : t∈varPoly n i := by
          change t∈wireNetwork n (formulaCode f).length (varPoly n) p.gates i at ht
          rwa [eq] at ht
        have deg := (degreeOK_iff.mp (var_cap n i)).2 t mem
        omega
  obtain ⟨valid,_⟩ := Bool.and_eq_true_iff.mp ok
  have wf : WellFormed (formulaCode f).length p.gates := ExtendedResolution.records_well_formed valid
  have plen : p.gates.length=p.records.length := by simp [ExtendedPC.Certificate.gates]
  have bad := extended_three_semantic_obstruction bd ns (fun c hc => Nat.le_of_eq (width c hc))
    kp ex (by omega) (Nat.le_refl _) p cap
    (fun _ al _ hi => padded_network_identity al ns hi)
    (fun _ al => padded_network_model al wf (by rw [plen]; exact Nat.le_refl _))
  rw [bad] at ok
  contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
