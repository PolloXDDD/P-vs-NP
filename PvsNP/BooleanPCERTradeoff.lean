import PvsNP.BooleanPCResolutionWidth
import PvsNP.BooleanPCWireCountExact

/-! A width/resource tradeoff for the original extended-resolution
checker. The translation uses only its own gate constraints and
never allocates further extension variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints Model)
open ParityProjection (value)

def ERWidth (f : Formula) (p : ExtendedResolution.Certificate) (W : Nat) : Prop :=
  ∃ out,ResolutionProof.run (p.extended (formulaCode f).length f) p.steps=some out ∧
    boundedWidth W out

theorem er_width_derivation {f : Formula} {p : ExtendedResolution.Certificate} {W : Nat}
    (checked : ExtendedResolution.verify f p=true) (width : ERWidth f p W) :
    Derivable ((formulaCode f).length+p.records.length) (2*W)
      (polynomialInputs ((formulaCode f).length+p.records.length)
        (p.extended (formulaCode f).length f)) (constant ((formulaCode f).length+p.records.length) 1) := by
  obtain ⟨valid,verify⟩ := ExtendedResolution.verify_exact.mp checked
  obtain ⟨out,ok,empty⟩ := (ResolutionProof.verify_iff _ _).mp verify
  obtain ⟨g,run,width⟩ := width
  have eq : g=out := Option.some.inj (run.symm.trans ok)
  subst g
  have wf := ExtendedResolution.records_well_formed valid
  have bd : BooleanPolynomial.Bounded (formulaCode f).length f :=
    fun c hc l hl => lit_lt_formula hc hl
  exact resolution_width_refutation
    (extension_cnf_bounded bd wf (by simp [ExtendedResolution.Certificate.gates]))
    width ok empty

theorem er_semantic_width_obstruction {n k W r : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (scope : ∀ c∈f,clauseWidth c≤k*(2*W+1))
    (ex : BoundaryExpansion n f r 1 2) (rp : 0<r)
    (budget : 4*(k*(2*W+1)+1)≤r) (p : ExtendedResolution.Certificate)
    (width : ERWidth f p W) {w : Nat→Poly}
    (cap : ∀ i,degreeOK n k (w i)=true)
    (identity : ∀ a : Bits,a.length=n→∀ i<n,odd (eval a (w i))=value a i)
    (model : ∀ a : Bits,a.length=n→Model
      (value (wireBits w a 0 ((formulaCode f).length+p.records.length)))
      (constraints (formulaCode f).length p.gates)) :
    ExtendedResolution.verify f p=false := by
  cases e : ExtendedResolution.verify f p
  · rfl
  · obtain ⟨valid,_⟩ := ExtendedResolution.verify_exact.mp e
    let start := (formulaCode f).length
    let m := start+p.records.length
    have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
    have plen : p.gates.length=p.records.length := by simp [ExtendedResolution.Certificate.gates]
    have sm : start+p.gates.length≤m := by rw [plen]; exact Nat.le_refl _
    have h := er_width_derivation e width
    have elim := augmented_extension_elimination (m := m) (d := 2*W)
      wf sm (by omega) bd scope cap identity model h
    have yes := derivable_refutation_detect bd scope elim
    have no := expansion_detect_false (d := k*(2*W+1)) ex (by decide) rp (by omega)
    rw [no] at yes
    contradiction

theorem er_count_width_obstruction {n k W r : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (scope : ∀ c∈f,clauseWidth c≤k*(2*W+1))
    (ex : BoundaryExpansion n f r 1 2) (rp : 0<r)
    (budget : 4*(k*(2*W+1)+1)≤r) (p : ExtendedResolution.Certificate)
    (width : ERWidth f p W) (charge : 1+nonlinearCount p.gates≤k) :
    ExtendedResolution.verify f p=false := by
  cases e : ExtendedResolution.verify f p
  · rfl
  · obtain ⟨valid,_⟩ := ExtendedResolution.verify_exact.mp e
    let start := (formulaCode f).length
    let m := start+p.records.length
    have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
    have plen : p.gates.length=p.records.length := by simp [ExtendedResolution.Certificate.gates]
    have sm : start+p.gates.length≤m := by rw [plen]; exact Nat.le_refl _
    have bad := er_semantic_width_obstruction (w := chargedWires n m start p.gates)
      bd ns scope ex rp budget p width
      (fun i => cap_mono (charged_wires_cap n m start p.gates i) charge)
      (fun _ al _ hi => charged_wires_identity al ns wf sm hi)
      (fun _ al => charged_wires_model al wf sm)
    rw [e] at bad
    contradiction

theorem er_depth_width_obstruction {n h W r : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (scope : ∀ c∈f,clauseWidth c≤2^h*(2*W+1))
    (ex : BoundaryExpansion n f r 1 2) (rp : 0<r)
    (budget : 4*(2^h*(2*W+1)+1)≤r) (p : ExtendedResolution.Certificate)
    (width : ERWidth f p W)
    (depth : ∀ i,depthNetwork (formulaCode f).length (fun _ => 0) p.gates i≤h) :
    ExtendedResolution.verify f p=false := by
  cases e : ExtendedResolution.verify f p
  · rfl
  · obtain ⟨valid,_⟩ := ExtendedResolution.verify_exact.mp e
    let start := (formulaCode f).length
    let m := start+p.records.length
    have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
    have plen : p.gates.length=p.records.length := by simp [ExtendedResolution.Certificate.gates]
    have sm : start+p.gates.length≤m := by rw [plen]; exact Nat.le_refl _
    have cap : ∀ i,degreeOK n (2^h) (wireNetwork n start (varPoly n) p.gates i)=true := by
      intro i
      apply cap_mono (wire_network_cap (var_cap n) p.gates i)
      exact Nat.le_trans (network_profile_depth (b := fun _ => 1) (h := fun _ => 0)
        (fun _ => by decide) _ _ i) (Nat.pow_le_pow_right (by decide) (depth i))
    have bad := er_semantic_width_obstruction
      bd ns scope ex rp budget p width cap
      (fun _ al _ hi => padded_network_identity al ns hi)
      (fun _ al => padded_network_model al wf sm)
    rw [e] at bad
    contradiction

/-- A single hard family for a prescribed resolution width and
nonlinear budget, including arbitrary numbers of affine gates. -/
theorem width_three_er_resource_barrier {n k W : Nat} (n7 : 7≤n) (kp : 0<k) (Wh : 3≤W)
    (large : radiusConstant*(4*(k*(2*W+1)+1))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedResolution.Certificate,ExtendedResolution.verify f p=true →
        ERWidth f p W → k≤nonlinearCount p.gates := by
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 large
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  have cap3 : 3≤k*(2*W+1) := by
    calc
      3 ≤ 2*W+1 := by omega
      _ = 1*(2*W+1) := by simp
      _ ≤ k*(2*W+1) := Nat.mul_le_mul_right _ (by omega)
  have scope : ∀ c∈f,clauseWidth c≤k*(2*W+1) :=
    fun c hc => Nat.le_trans (scope_width_three width c hc) cap3
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p ok w
  by_cases e : k≤nonlinearCount p.gates
  · exact e
  · have bad := er_count_width_obstruction bd ns scope ex (by omega) (Nat.le_refl _) p w (by omega)
    rw [bad] at ok
    contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
