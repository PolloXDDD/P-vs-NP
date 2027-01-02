import PvsNP.ExtendedPCReverse

/-! The two actual encoded extended proof systems are polynomially
size-simulating each other on width-three CNFs. Transfer polynomial
boundedness without claiming either system is polynomially bounded.
This is a proof-size statement, not a polynomial-time algorithm
for finding or translating proofs. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedPC
open ResolutionProof (TransportMeasures PolynomialCost cost_add cost_mul cost_pow cost_const
  cost_input_bits cost_source_steps)

def forwardDimension (x : TransportMeasures) : Nat :=
  let N := x.inputBits
  let W := x.sourceSteps
  let H := N+W
  H+(1+4*H)*(N+4*W)+(6+20*H)*W

def forwardTraceBound (x : TransportMeasures) : Nat :=
  let B := (forwardDimension x+1)^3
  (B+1)*(B+3)

def forwardWordCost (x : TransportMeasures) : Nat :=
  let N := x.inputBits
  let M := forwardDimension x
  let T := forwardTraceBound x
  1+M*(2*M+22)+T*(2*(M+N+4*M+T)+8)

theorem forward_dimension_polynomial : PolynomialCost forwardDimension := by
  have N := cost_input_bits
  have W := cost_source_steps
  have H := cost_add N W
  exact cost_add (cost_add H (cost_mul (cost_add (cost_const 1) (cost_mul (cost_const 4) H))
    (cost_add N (cost_mul (cost_const 4) W))))
    (cost_mul (cost_add (cost_const 6) (cost_mul (cost_const 20) H)) W)

theorem forward_trace_polynomial : PolynomialCost forwardTraceBound := by
  have B := cost_pow (cost_add forward_dimension_polynomial (cost_const 1)) 3
  exact cost_mul (cost_add B (cost_const 1)) (cost_add B (cost_const 3))

theorem forward_word_polynomial : PolynomialCost forwardWordCost := by
  have N := cost_input_bits
  have M := forward_dimension_polynomial
  have T := forward_trace_polynomial
  exact cost_add (cost_add (cost_const 1)
    (cost_mul M (cost_add (cost_mul (cost_const 2) M) (cost_const 22))))
    (cost_mul T (cost_add (cost_mul (cost_const 2)
      (cost_add (cost_add (cost_add M N) (cost_mul (cost_const 4) M)) T)) (cost_const 8)))

theorem forward_degree_three_word :
    ∃ b : Bound,∀ f w,(∀ c∈f,c.length≤3) →
      ExtendedResolution.verifyWord f w=true →
      ∃ v,verifyWord f v=true ∧ v.length≤b.atSize ((formulaCode f).length+w.length) := by
  obtain ⟨b,hb⟩ := forward_word_polynomial
  refine ⟨b,?_⟩
  intro f w width ok
  let N := (formulaCode f).length
  let W := w.length
  let x : TransportMeasures := ⟨0,0,0,N,0,W⟩
  have inside : x.Within (N+W) := by
    change 0≤N+W ∧ 0≤N+W ∧ 0≤N+W ∧ N≤N+W ∧ 0≤N+W ∧ W≤N+W
    omega
  obtain ⟨v,yes,len⟩ := simulate_resolution_word width ok
  exact ⟨v,yes,Nat.le_trans len (hb x _ inside)⟩

/-- The composition of an input-size bound and a simulation bound
is polynomial with an explicit new coefficient and exponent. -/
theorem proof_bound_compose (a b : Bound) (n : Nat) :
    b.atSize (n+a.atSize n)≤
      (⟨b.c*(a.c+2)^b.k,(a.k+1)*b.k⟩ : Bound).atSize n := by
  have p : (n+1)^a.k≤(n+1)^(a.k+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have q : n+1≤(n+1)^(a.k+1) := by
    have e := Nat.pow_le_pow_right (n := n+1) (by omega) (show 1≤a.k+1 by omega)
    simpa only [Nat.pow_one] using e
  have r := Nat.mul_le_mul_left a.c p
  have h : n+a.atSize n+1≤(a.c+2)*(n+1)^(a.k+1) := by
    unfold Bound.atSize
    rw [Nat.add_mul]
    omega
  have pow := Nat.mul_le_mul_left b.c (Nat.pow_le_pow_left h b.k)
  rw [Nat.mul_pow] at pow
  unfold Bound.atSize
  change b.c*(n+a.atSize n+1)^b.k≤(b.c*(a.c+2)^b.k)*(n+1)^((a.k+1)*b.k)
  rw [Nat.pow_mul,Nat.mul_assoc]
  exact pow

def WidthThreePolynomialBounded (checker : Formula→Bits→Bool) : Prop :=
  ∃ b : Bound,∀ f,(∀ c∈f,c.length≤3) → ¬Satisfiable f →
    ∃ w,checker f w=true ∧ w.length≤b.atSize (formulaCode f).length

/-- Equivalence of polynomial proof boundedness on width-three
formulas. This is conditional on one system having short proofs;
neither direction establishes that premise. -/
theorem width_three_polynomial_bounded_iff :
    WidthThreePolynomialBounded ExtendedResolution.verifyWord ↔
      WidthThreePolynomialBounded verifyWord := by
  constructor
  · rintro ⟨a,A⟩
    obtain ⟨b,B⟩ := forward_degree_three_word
    refine ⟨⟨b.c*(a.c+2)^b.k,(a.k+1)*b.k⟩,?_⟩
    intro f width unsat
    obtain ⟨w,ok,len⟩ := A f width unsat
    obtain ⟨v,yes,size⟩ := B f w width ok
    exact ⟨v,yes,Nat.le_trans size (Nat.le_trans (b.mono (Nat.add_le_add_left len _))
      (proof_bound_compose a b _))⟩
  · rintro ⟨a,A⟩
    obtain ⟨b,B⟩ := reverse_degree_three_word
    refine ⟨⟨b.c*(a.c+2)^b.k,(a.k+1)*b.k⟩,?_⟩
    intro f width unsat
    obtain ⟨w,ok,len⟩ := A f width unsat
    obtain ⟨v,yes,size⟩ := B f w ok
    exact ⟨v,yes,Nat.le_trans size (Nat.le_trans (b.mono (Nat.add_le_add_left len _))
      (proof_bound_compose a b _))⟩

end PvsNP.CNF.ExtendedPC
