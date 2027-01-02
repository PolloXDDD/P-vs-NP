import PvsNP.ResolutionUniformCode

/-! All concrete costs are built from addition and multiplication
of the size parameters and fixed local proof constants. Establish
an actual polynomial Bound without evaluating the enormous fixed
local proof bounds into numerals. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

structure TransportMeasures where
  variables : Nat
  rowTerms : Nat
  clauseWidth : Nat
  inputBits : Nat
  clauseCount : Nat
  sourceSteps : Nat

def TransportMeasures.Within (x : TransportMeasures) (s : Nat) : Prop :=
  x.variables≤s ∧ x.rowTerms≤s ∧ x.clauseWidth≤s ∧ x.inputBits≤s ∧
    x.clauseCount≤s ∧ x.sourceSteps≤s

def PolynomialCost (f : TransportMeasures→Nat) : Prop :=
  ∃ b : Bound,∀ x s,x.Within s→f x≤b.atSize s

theorem cost_const (c : Nat) : PolynomialCost (fun _ => c) := by
  refine ⟨⟨c,0⟩,fun _ _ _ => ?_⟩
  simp only [Bound.atSize,Nat.pow_zero,Nat.mul_one]
  exact Nat.le_refl _

theorem cost_of_linear {f : TransportMeasures→Nat}
    (h : ∀ x s,x.Within s→f x≤s) : PolynomialCost f := by
  refine ⟨⟨1,1⟩,fun x s fit => ?_⟩
  simp only [Bound.atSize,Nat.pow_one,Nat.one_mul]
  exact Nat.le_trans (h x s fit) (Nat.le_succ _)

theorem cost_variables : PolynomialCost TransportMeasures.variables :=
  cost_of_linear (fun _ _ h => h.1)
theorem cost_row_terms : PolynomialCost TransportMeasures.rowTerms :=
  cost_of_linear (fun _ _ h => h.2.1)
theorem cost_clause_width : PolynomialCost TransportMeasures.clauseWidth :=
  cost_of_linear (fun _ _ h => h.2.2.1)
theorem cost_input_bits : PolynomialCost TransportMeasures.inputBits :=
  cost_of_linear (fun _ _ h => h.2.2.2.1)
theorem cost_clause_count : PolynomialCost TransportMeasures.clauseCount :=
  cost_of_linear (fun _ _ h => h.2.2.2.2.1)
theorem cost_source_steps : PolynomialCost TransportMeasures.sourceSteps :=
  cost_of_linear (fun _ _ h => h.2.2.2.2.2)

theorem cost_add {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => f x+g x) := by
  obtain ⟨a,A⟩ := hf
  obtain ⟨b,B⟩ := hg
  refine ⟨⟨a.c+b.c,max a.k b.k⟩,fun x s h => ?_⟩
  have p : (s+1)^a.k≤(s+1)^(max a.k b.k) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have q : (s+1)^b.k≤(s+1)^(max a.k b.k) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  unfold Bound.atSize at *
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans (A x s h) (Nat.mul_le_mul_left _ p))
    (Nat.le_trans (B x s h) (Nat.mul_le_mul_left _ q))

theorem cost_mul {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => f x*g x) := by
  obtain ⟨a,A⟩ := hf
  obtain ⟨b,B⟩ := hg
  refine ⟨⟨a.c*b.c,a.k+b.k⟩,fun x s h => ?_⟩
  have bound := Nat.mul_le_mul (A x s h) (B x s h)
  unfold Bound.atSize at bound ⊢
  rw [Nat.pow_add]
  change f x*g x≤(a.c*b.c)*((s+1)^a.k*(s+1)^b.k)
  exact Nat.le_trans bound (Nat.le_of_eq (by ac_rfl))

theorem cost_pow {f : TransportMeasures→Nat} (h : PolynomialCost f) (k : Nat) :
    PolynomialCost (fun x => f x^k) := by
  induction k with
  | zero => exact cost_const 1
  | succ k ih =>
    have z := cost_mul ih h
    simpa only [Nat.pow_succ] using z

theorem cost_word_gate {f : TransportMeasures→Nat} (hf : PolynomialCost f) :
    PolynomialCost (fun x => wordGateBound (f x)) :=
  cost_mul (cost_add (cost_const 1) hf) (cost_add (cost_add (cost_pow hf 2) hf) (cost_const 1))

theorem cost_move {f : TransportMeasures→Nat} (hf : PolynomialCost f) :
    PolynomialCost (fun x => moveCost (f x)) :=
  cost_add (cost_add (cost_add (cost_mul (cost_const binaryRuleCost) hf)
    (cost_const exchangeCost)) (cost_const cancelCost)) (cost_const duplicateCost)

theorem cost_block_move {f : TransportMeasures→Nat} (hf : PolynomialCost f) :
    PolynomialCost (fun x => blockMoveCost (f x)) :=
  cost_add (cost_const (2*localSteps 2 2)) (cost_move hf)

theorem cost_normalize {f : TransportMeasures→Nat} (hf : PolynomialCost f) :
    PolynomialCost (fun x => normalizeCost (f x)) :=
  cost_mul (cost_add (cost_block_move hf) (cost_const transCost)) (cost_add (cost_pow hf 2) hf)

theorem cost_compare {f g : TransportMeasures→Nat} (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => compareCost (f x) (g x)) :=
  cost_add (cost_add (cost_add (cost_add (cost_normalize hf) (cost_normalize hg))
    (cost_const (2*localSteps 2 2))) (cost_mul (cost_const binaryRuleCost) hf))
    (cost_const (2*transCost))

theorem cost_replace {f g : TransportMeasures→Nat} (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => replaceCost (f x) (g x)) :=
  cost_add (cost_add (cost_mul hf hg) (cost_const (2*localSteps 2 2)))
    (cost_mul (cost_const binaryRuleCost) hg)

theorem cost_polynomial_compare {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => polynomialCompareCost (f x) (g x) (h x)) :=
  cost_add (cost_add (cost_add (cost_replace (cost_compare hf hf) hg)
    (cost_replace (cost_compare hf hf) hh)) (cost_compare hg hh)) (cost_const (2*transCost))

theorem cost_concat_zero {f : TransportMeasures→Nat}
    (hf : PolynomialCost f) :
    PolynomialCost (fun x => concatZeroCost (f x)) :=
  (cost_add (cost_add (cost_const (2*(2*localSteps 2 2))) (cost_mul (cost_const (binaryRuleCost)) hf)) (cost_const (2*localSteps 3 2)))

theorem cost_concat_equality {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => concatEqualityCost (f x) (g x)) :=
  (cost_add (cost_add (cost_add (cost_add (cost_const (2*localSteps 2 2)) (cost_mul (cost_const (binaryRuleCost)) hf)) (cost_const (sumIdentityCost))) (cost_const (transCost))) (cost_mul (cost_const (sumStepCost)) hg))

theorem cost_append_factor {f : TransportMeasures→Nat}
    (hf : PolynomialCost f) :
    PolynomialCost (fun x => appendFactorCost (f x)) :=
  (cost_add (cost_add (cost_const (2*localSteps 2 2)) (cost_mul (cost_const (binaryRuleCost)) hf)) (cost_const (binaryRuleCost)))

theorem cost_variable_factor {f : TransportMeasures→Nat}
    (hf : PolynomialCost f) :
    PolynomialCost (fun x => variableFactorCost (f x)) :=
  (cost_add (cost_add (cost_append_factor (cost_add hf (cost_const (1)))) (cost_compare (cost_add hf (cost_const (1))) (cost_add hf (cost_const (1))))) (cost_const (transCost)))

theorem cost_dist_zero {f : TransportMeasures→Nat}
    (hf : PolynomialCost f) :
    PolynomialCost (fun x => distZeroCost (f x)) :=
  (cost_add (cost_add (cost_add (cost_const (2*localSteps 5 3)) (cost_const (2*localSteps 2 2))) (cost_mul (cost_const (distributionCost)) hf)) (cost_const (localSteps 3 2)))

theorem cost_dist_equality {f : TransportMeasures→Nat}
    (hf : PolynomialCost f) :
    PolynomialCost (fun x => distEqualityCost (f x)) :=
  (cost_add (cost_add (cost_const (localSteps 5 3)) (cost_const (2*localSteps 2 2))) (cost_mul (cost_const (distributionCost)) hf))

theorem cost_raw_variable_gate {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => rawVarGateCost (f x) (g x)) :=
  (cost_add (cost_add (cost_add (cost_add (cost_const (2)) (cost_mul (cost_const (3)) hg)) (cost_mul (cost_add hf (cost_const (2))) hg)) (cost_const (1))) (cost_mul (cost_word_gate (cost_add hf (cost_const (1)))) hg))

theorem cost_raw_variable_proof {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => rawVarProofCost (f x) (g x)) :=
  (cost_add (cost_add (cost_dist_zero hg) (cost_replace (cost_variable_factor hf) hg)) (cost_const (localSteps 3 2)))

theorem cost_raw_variable_equality {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => rawVarEqualityCost (f x) (g x)) :=
  (cost_add (cost_add (cost_replace (cost_variable_factor hf) hg) (cost_dist_equality hg)) (cost_const (transCost)))

theorem cost_reduce_gate {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => reduceRowGateCost (f x) (g x) (h x)) :=
  (cost_add (cost_add (cost_add (cost_mul (cost_add hf (cost_const (2))) hh) (cost_const (1))) (cost_word_gate hg)) (cost_word_gate hh))

theorem cost_reduce_proof {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => reduceRowProofCost (f x) (g x) (h x)) :=
  (cost_add (cost_polynomial_compare hf hg hh) (cost_const (localSteps 3 2)))

theorem cost_add_gate {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => addGateCost (f x) (g x) (h x)) :=
  (cost_add (cost_add (cost_add (cost_add (cost_add hg (cost_const (1))) (cost_mul (cost_add hf (cost_const (2))) hh)) (cost_const (1))) (cost_word_gate hg)) (cost_word_gate hh))

theorem cost_add_proof {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => addProofCost (f x) (g x) (h x)) :=
  (cost_add (cost_add (cost_concat_zero hg) (cost_polynomial_compare hf hg hh)) (cost_const (localSteps 3 2)))

theorem cost_sum_gate {f g h i : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) (hi : PolynomialCost i) :
    PolynomialCost (fun x => sumEqualityGateCost (f x) (g x) (h x) (i x)) :=
  (cost_add (cost_add (cost_add_gate hf (cost_add hg hh) hi) hh) (cost_const (1)))

theorem cost_sum_proof {f g h i : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) (hi : PolynomialCost i) :
    PolynomialCost (fun x => sumEqualityProofCost (f x) (g x) (h x) (i x)) :=
  (cost_add (cost_add (cost_concat_equality hg hh) (cost_polynomial_compare hf (cost_add hg hh) hi)) (cost_const (transCost)))

theorem cost_variable_gate {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => variableGateCost (f x) (g x)) :=
  (cost_add (cost_raw_variable_gate hf hg) (cost_reduce_gate hf hg hg))

theorem cost_variable_proof {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => variableProofCost (f x) (g x)) :=
  (cost_add (cost_raw_variable_proof hf hg) (cost_reduce_proof hf hg hg))

theorem cost_complement_gate {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => complementGateCost (f x) (g x)) :=
  (cost_add (cost_raw_variable_gate hf hg) (cost_add_gate hf (cost_mul (cost_const (2)) hg) (cost_mul (cost_const (2)) hg)))

theorem cost_complement_proof {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => complementProofCost (f x) (g x)) :=
  (cost_add (cost_raw_variable_proof hf hg) (cost_add_proof hf (cost_mul (cost_const (2)) hg) (cost_mul (cost_const (2)) hg)))

theorem cost_multiply_gate {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => multiplyGateCost (f x) (g x)) :=
  (cost_add (cost_variable_gate hf hg) (cost_complement_gate hf hg))

theorem cost_multiply_proof {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => multiplyProofCost (f x) (g x)) :=
  (cost_add (cost_variable_proof hf hg) (cost_complement_proof hf hg))

theorem cost_derived_gate {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => derivedGateCost (f x) (g x)) :=
  (cost_add (cost_add_gate hf (cost_mul (cost_const (2)) hg) (cost_mul (cost_const (2)) hg)) (cost_multiply_gate hf hg))

theorem cost_derived_proof {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => derivedProofCost (f x) (g x)) :=
  (cost_add (cost_add_proof hf (cost_mul (cost_const (2)) hg) (cost_mul (cost_const (2)) hg)) (cost_multiply_proof hf hg))

theorem cost_variable_equality_gate {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => variableEqualityGateCost (f x) (g x) (h x)) :=
  (cost_add (cost_raw_variable_gate hf hg) (cost_reduce_gate hf hg hh))

theorem cost_variable_equality_proof {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => variableEqualityProofCost (f x) (g x) (h x)) :=
  (cost_add (cost_add (cost_raw_variable_equality hf hg) (cost_polynomial_compare hf hg hh)) (cost_const (transCost)))

theorem cost_complement_equality_gate {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => complementEqualityGateCost (f x) (g x) (h x)) :=
  (cost_add (cost_add (cost_raw_variable_gate hf hg) (cost_sum_gate hf hg hg hh)) (cost_const (2)))

theorem cost_complement_equality_proof {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => complementEqualityProofCost (f x) (g x) (h x)) :=
  (cost_add (cost_add (cost_add (cost_raw_variable_equality hf hg) (cost_sum_proof hf hg hg hh)) (cost_const (complementLocalCost))) (cost_const (transCost)))

theorem cost_clause_step_gate {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => clauseStepUniformGate (f x) (g x)) :=
  (cost_add (cost_add (cost_variable_equality_gate hf hg (cost_mul (cost_const (2)) hg)) (cost_complement_equality_gate hf hg (cost_mul (cost_const (2)) hg))) (cost_reduce_gate hf (cost_mul (cost_const (2)) hg) hg))

theorem cost_clause_step_proof {f g : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) :
    PolynomialCost (fun x => clauseStepUniformProof (f x) (g x)) :=
  (cost_add (cost_add (cost_add (cost_add (cost_add (cost_variable_equality_proof hf hg (cost_mul (cost_const (2)) hg)) (cost_complement_equality_proof hf hg (cost_mul (cost_const (2)) hg))) (cost_polynomial_compare hf (cost_mul (cost_const (2)) hg) hg)) (cost_const (literalWireCost))) (cost_const (binaryRuleCost))) (cost_const (2*transCost)))

theorem cost_clause_uniform_gate {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => clauseUniformGate (f x) (g x) (h x)) :=
  (cost_add (cost_add (cost_add (cost_add (cost_const (1)) (cost_mul (cost_const (2)) hh)) hf) (cost_const (3))) (cost_mul (cost_clause_step_gate hf hg) hh))

theorem cost_clause_uniform_proof {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => clauseUniformProof (f x) (g x) (h x)) :=
  (cost_add (cost_add (cost_add (cost_add (cost_mul (cost_const (5)) hh) (cost_const (localSteps 6 3))) (cost_const (2*localSteps 2 2))) (cost_mul (cost_clause_step_proof hf hg) hh)) (cost_const (localSteps 3 2)))

theorem cost_uniform_full_gate {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => uniformFullGateCost (f x) (g x) (h x)) :=
  (cost_add (cost_clause_uniform_gate hf hg hh) (cost_derived_gate hf hg))

theorem cost_uniform_full_proof {f g h : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) :
    PolynomialCost (fun x => uniformFullProofCost (f x) (g x) (h x)) :=
  (cost_add (cost_clause_uniform_proof hf hg hh) (cost_derived_proof hf hg))

theorem cost_resolution_word {f g h i : TransportMeasures→Nat}
    (hf : PolynomialCost f) (hg : PolynomialCost g) (hh : PolynomialCost h) (hi : PolynomialCost i) :
    PolynomialCost (fun x => resolutionWordCost (f x) (g x) (h x) (i x)) :=
  (cost_add (cost_add (cost_const (1)) (cost_mul hh (cost_add (cost_mul (cost_const (2)) (cost_add hf hh)) (cost_const (22))))) (cost_mul hi (cost_add (cost_add (cost_add hf hh) (cost_mul (cost_const (2)) (cost_add (cost_add hg (cost_mul (cost_const (4)) hh)) hi))) (cost_const (3)))))

def fullTransportCost (x : TransportMeasures) : Nat :=
  resolutionWordCost x.inputBits x.clauseCount
    (x.variables+uniformFullGateCost x.variables x.rowTerms x.clauseWidth*x.sourceSteps)
    (uniformFullProofCost x.variables x.rowTerms x.clauseWidth*x.sourceSteps+localSteps 6 3+1)

theorem full_transport_polynomial : PolynomialCost fullTransportCost :=
  cost_resolution_word cost_input_bits cost_clause_count
    (cost_add cost_variables (cost_mul (cost_uniform_full_gate cost_variables cost_row_terms cost_clause_width)
      cost_source_steps))
    (cost_add (cost_add (cost_mul (cost_uniform_full_proof cost_variables cost_row_terms cost_clause_width)
      cost_source_steps) (cost_const (localSteps 6 3))) (cost_const 1))

end PvsNP.CNF.ResolutionProof
