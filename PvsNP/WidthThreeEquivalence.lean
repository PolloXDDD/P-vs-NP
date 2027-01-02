import PvsNP.WidthThreeTransport

/-! Polynomial boundedness of actual extended-resolution words is
equivalent for arbitrary formulas and width-three formulas. -/
set_option autoImplicit false
namespace PvsNP.CNF.WidthThree
open ResolutionProof PolyBounds

theorem word_cost_input_mono {n F h G S : Nat} (hn : n≤h) (hf : F≤h) :
    resolutionWordCost n F G S≤resolutionWordCost h h G S := by
  unfold resolutionWordCost
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left G (by omega)) 1)
    (Nat.mul_le_mul_left S (by omega))

def transportCap (b : Bound) (h : Nat) : Nat :=
  resolutionWordCost h h (b.atSize h+h) (4*h*h+h)

theorem transport_cap_poly (b : Bound) : Poly (transportCap b) := by
  have g := add (ofBound b) identity
  have s := add (mul (mul (const 4) identity) identity) identity
  exact add (add (const 1) (mul g (add (mul (const 2) (add identity g)) (const 22))))
    (mul s (add (add (add identity g) (mul (const 2) (add (add identity (mul (const 4) g)) s))) (const 3)))

theorem transport_word_polynomial :
    ∃ b : Bound,∀ f word,ExtendedResolution.verifyWord (reducedFormula f) word=true →
      ∃ target,ExtendedResolution.verifyWord f target=true ∧
        target.length≤b.atSize ((formulaCode f).length+word.length) := by
  obtain ⟨a,A⟩ := width_cap_poly
  obtain ⟨b,B⟩ := transport_cap_poly a
  refine ⟨b,?_⟩
  intro f word ok
  obtain ⟨target,checked,len⟩ := transport_word_structural ok
  let N := (formulaCode f).length
  let H := N+word.length
  have nH : N≤H := by omega
  have wH : word.length≤H := by omega
  have fn : f.length≤N := clause_count_encoded f
  have g : (formulaCode (reducedFormula f)).length+word.length≤a.atSize H+H :=
    Nat.add_le_add (Nat.le_trans (reduced_formula_size f) (Nat.le_trans (A N) (a.mono nH))) wH
  have s : 4*N*f.length+word.length≤4*H*H+H :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 4 nH) (Nat.le_trans fn nH)) wH
  exact ⟨target,checked,Nat.le_trans len (Nat.le_trans (resolution_word_cost_mono g s)
    (Nat.le_trans (word_cost_input_mono nH (Nat.le_trans fn nH)) (B H)))⟩

/-- Both directions concern actual accepted proof words and their
encoded bit lengths, not merely satisfiability or static verifiers. -/
theorem arbitrary_width_three_bounded_iff :
    ExtendedResolution.Trace.ExtendedPolynomialBounded ↔
      ExtendedPC.WidthThreePolynomialBounded ExtendedResolution.verifyWord := by
  constructor
  · rintro ⟨b,B⟩
    exact ⟨b,fun f _ unsat => B f unsat⟩
  · rintro ⟨a,A⟩
    obtain ⟨b,B⟩ := transport_word_polynomial
    obtain ⟨d,D⟩ := comp (ofBound a) width_cap_poly
    obtain ⟨p,P⟩ := comp (ofBound b) (add identity (ofBound d))
    refine ⟨p,?_⟩
    intro f unsat
    let F := reducedFormula f
    have no : ¬Satisfiable F := fun h => unsat ((reduced_formula_sat f).mp h)
    obtain ⟨w,ok,len⟩ := A F (reduced_formula_width f) no
    obtain ⟨target,checked,sz⟩ := B f w ok
    have bw : w.length≤d.atSize (formulaCode f).length :=
      Nat.le_trans len (Nat.le_trans (a.mono (reduced_formula_size f)) (D _))
    exact ⟨target,checked,Nat.le_trans sz (Nat.le_trans (b.mono (Nat.add_le_add_left bw _)) (P _))⟩

theorem arbitrary_extended_degree_three_bounded_iff :
    ExtendedResolution.Trace.ExtendedPolynomialBounded ↔
      ExtendedPC.WidthThreePolynomialBounded ExtendedPC.verifyWord :=
  arbitrary_width_three_bounded_iff.trans ExtendedPC.width_three_polynomial_bounded_iff

end PvsNP.CNF.WidthThree
