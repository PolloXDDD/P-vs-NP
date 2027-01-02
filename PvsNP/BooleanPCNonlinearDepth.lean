import PvsNP.BooleanPCNonlinearCount

/-! Nonlinear depth is a separate resource from nonlinear gate count.
Affine gates propagate the maximum prior depth; a quadratic gate
increases it by one. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate)

def gateDepth (b : Nat→Nat) : Gate→Nat
  | .constant _ => 0
  | .unary i _ => b i
  | .binary i j f => max (b i) (b j)+nonlinearCharge (.binary i j f)

def depthNetwork (start : Nat) (b : Nat→Nat) : List Gate→Nat→Nat
  | [] => b
  | g::gs => depthNetwork (start+1) (replaceWire b start (gateDepth b g)) gs

theorem gate_profile_depth {b h : Nat→Nat} (le : ∀ i,b i≤2^(h i)) (g : Gate) :
    gateWireDegree b g≤2^(gateDepth h g) := by
  cases g with
  | constant v => simp [gateWireDegree,gateDepth]
  | unary i f => exact le i
  | binary i j f =>
    let D := max (h i) (h j)
    have a : b i≤2^D := Nat.le_trans (le i) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    have c : b j≤2^D := Nat.le_trans (le j) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
    change (if quadraticBit f then b i+b j else max (b i) (b j))≤
      2^(D+(if quadraticBit f then 1 else 0))
    cases z : quadraticBit f
    · simpa using Nat.max_le.mpr ⟨a,c⟩
    · simp only [ite_true,Nat.pow_succ]
      omega

theorem network_profile_depth {b h : Nat→Nat} (le : ∀ i,b i≤2^(h i))
    (start : Nat) (gs : List Gate) (i : Nat) :
    degreeNetwork start b gs i≤2^(depthNetwork start h gs i) := by
  induction gs generalizing start b h with
  | nil => exact le i
  | cons g gs ih =>
    apply ih
    intro j
    by_cases e : j=start
    · simpa [replaceWire,e] using gate_profile_depth le g
    · simpa [replaceWire,e] using le j

theorem depth_network_outside (start : Nat) (b : Nat→Nat) (gs : List Gate)
    (i : Nat) (outside : i<start ∨ start+gs.length≤i) :
    depthNetwork start b gs i=b i := by
  induction gs generalizing start b with
  | nil => rfl
  | cons g gs ih =>
    have no : i≠start := by
      simp only [List.length_cons] at outside
      omega
    have rest : i<start+1 ∨ start+1+gs.length≤i := by
      simp only [List.length_cons] at outside
      omega
    change depthNetwork (start+1) (replaceWire b start (gateDepth b g)) gs i=_
    rw [ih _ _ rest]
    simp [replaceWire,no]

/-- Bounded nonlinear depth gives a degree cap even if the circuit
uses arbitrarily many gates at this depth. -/
theorem depth_extension_obstruction {n h r : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (width : ∀ c∈f,c.length≤3)
    (ex : BoundaryExpansion n f r 1 2) (rp : 0<r)
    (budget : 4*(4*2^h+1)≤r) (p : ExtendedPC.Certificate)
    (depth : ∀ i,depthNetwork (formulaCode f).length (fun _ => 0) p.gates i≤h) :
    ExtendedPC.verify f p=false := by
  apply extended_three_profile_obstruction (k := 2^h) bd ns width
    (Nat.pow_pos (by decide)) ex rp budget p
  intro i
  exact Nat.le_trans (network_profile_depth (b := fun _ => 1) (h := fun _ => 0)
    (fun _ => by decide) _ _ i) (Nat.pow_le_pow_right (by decide) (depth i))

theorem width_three_nonlinear_depth_barrier {n h : Nat} (n7 : 7≤n)
    (large : radiusConstant*(4*(4*2^h+1))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedPC.Certificate,ExtendedPC.verify f p=true →
        ∃ i,(formulaCode f).length≤i ∧ i<(formulaCode f).length+p.gates.length ∧
          h<depthNetwork (formulaCode f).length (fun _ => 0) p.gates i := by
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 large
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p ok
  apply Classical.byContradiction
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
    ex (by omega) (Nat.le_refl _) p depth
  rw [bad] at ok
  contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
