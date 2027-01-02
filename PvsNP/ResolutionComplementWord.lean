import PvsNP.ResolutionVariableMultiplyStep

/-! The other literal-falsity multiplier is 1-x. Over F₂, its
actual interleaved signed product has the same canonical XOR word
as p followed by the raw positive variable product. This is an
identity of explicit coefficient words, not a SAT inference. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly Term literalFalse mulTerm variableMask)
open BooleanPolynomial.Calculus (reduce)
open BooleanPolynomial.Degree (odd odd_add odd_mul odd_zero odd_one linear_append)
open DecisionDiagram.Branching.CoverTable (union)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def rawComplementProduct (n i : Nat) (p : Poly) : Poly :=
  BooleanPolynomial.mul p (literalFalse n ⟨i,true⟩)

theorem union_zero_right (s : Bits) : union s (List.replicate s.length false)=s := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [union,List.replicate_succ] at ih ⊢ <;> exact ih

theorem odd_neg_coeff (x : Int) : odd (-x)=odd x := by
  have q := odd_add x (-x)
  have e : x + (-x)=0 := by omega
  rw [e,odd_zero] at q
  cases h : odd x <;> cases k : odd (-x) <;> simp_all

theorem raw_complement_cons (n i : Nat) (t : Term) (p : Poly)
    (h : t.1.length=n) :
    rawComplementProduct n i (t::p)=t::(union t.1 (variableMask n i),-t.2)::rawComplementProduct n i p := by
  change [mulTerm t (List.replicate n false,1),mulTerm t (variableMask n i,-1)]++
    rawComplementProduct n i p=_
  have e : union t.1 (List.replicate n false)=t.1 := by rw [← h,union_zero_right]
  simp [mulTerm,e]

theorem raw_complement_length (n i : Nat) (p : Poly) :
    (rawComplementProduct n i p).length=2*p.length := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change ([mulTerm t (List.replicate n false,1),mulTerm t (variableMask n i,-1)]++
      rawComplementProduct n i ts).length=2*(t::ts).length
    rw [List.length_append,ih]
    simp
    omega

theorem raw_complement_fits {n i : Nat} {p : Poly}
    (fit : BooleanPolynomial.Fits n p) : BooleanPolynomial.Fits n (rawComplementProduct n i p) :=
  BooleanPolynomial.fits_mul fit (BooleanPolynomial.fits_literal n ⟨i,true⟩)

/-- Actual signed interleaved complement product is parity-identical
under arbitrary formal monomial values to the two explicit rows
p and x*p concatenated. There is no assignment enumeration. -/
theorem odd_linear_complement {n i : Nat} {p : Poly}
    (fit : BooleanPolynomial.Fits n p) (f : Bits→Bool) :
    odd (BooleanPolynomial.Degree.linear f (rawComplementProduct n i p))=
      Bool.xor (odd (BooleanPolynomial.Degree.linear f p))
        (odd (BooleanPolynomial.Degree.linear f (rawVarProduct n i p))) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rw [raw_complement_cons n i t ts (fit t (by simp)),raw_var_map]
    have tail := ih (fun u hu => fit u (by simp [hu]))
    rw [raw_var_map] at tail
    simp only [BooleanPolynomial.Degree.linear,odd_add,odd_mul,odd_neg_coeff,List.map_cons,variableTerm,tail]
    cases odd t.2 <;> cases f t.1 <;> cases f (union t.1 (variableMask n i)) <;>
      simp [indicator,odd_zero,odd_one] <;> cases odd (BooleanPolynomial.Degree.linear f ts) <;>
      cases odd (BooleanPolynomial.Degree.linear f (List.map (variableTerm n i) ts)) <;> rfl

theorem complement_word {n i : Nat} {p : Poly}
    (fit : BooleanPolynomial.Fits n p) (key : Bits→Nat) :
    normalizeFactors true (polynomialWord key (reduce (rawComplementProduct n i p)))=
      normalizeFactors true (polynomialWord key (p++rawVarProduct n i p)) := by
  apply normalize_xor_eq
  intro a
  rw [occurrence_polynomial_word,occurrence_polynomial_word,odd_linear_reduce,
    odd_linear_complement fit,linear_append,odd_add]

/-- The canonical equality needed for the complement rule is thus
derived directly from its real signed coefficient word. The original
concatenated block and the actual reduced complement row may use
independent monomial coordinates. -/
theorem allocated_complement_comparison {db : Formula} {n i L fresh u v : Nat}
    {p : Poly} {ms xs ys : List MonomialPlan}
    (fit : BooleanPolynomial.Fits n p)
    (valid : ∀ m∈ms,m.Valid db L) (lx : ∀ m∈xs,m∈ms) (ly : ∀ m∈ys,m∈ms)
    (earlier : ∀ m∈ms,m.output<fresh)
    (left : BlockRows db true u (monomialOutputs xs))
    (right : BlockRows db true v (monomialOutputs ys))
    (hx : RowAlignment (p++rawVarProduct n i p) xs)
    (hy : RowAlignment (reduce (rawComplementProduct n i p)) ys) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,PvsNP.CircuitCNF.WellFormed fresh gs ∧
      gs.length≤wordGateBound (2*p.length)+wordGateBound (reduce (rawComplementProduct n i p)).length ∧
      EqProof (db++PvsNP.CircuitCNF.constraints fresh gs)
        (blockOutput u (monomialOutputs xs)) (blockOutput v (monomialOutputs ys))
        (polynomialCompareCost L (2*p.length) (reduce (rawComplementProduct n i p)).length) := by
  have eq : normalizeFactors true (registryWord ms xs)=normalizeFactors true (registryWord ms ys) := by
    rw [aligned_word lx hx,aligned_word ly hy,complement_word fit]
  obtain ⟨gs,wf,g,proof⟩ := allocate_registry_comparison valid lx ly earlier left right eq
  have l := aligned_length hx
  rw [List.length_append,raw_var_length] at l
  have l' : xs.length≤2*p.length := by omega
  have r := aligned_length hy
  exact ⟨gs,wf,Nat.le_trans g (Nat.add_le_add (word_gate_bound_mono l') (word_gate_bound_mono r)),
    eq_proof_weaken proof (polynomial_compare_cost_mono l' r)⟩

end PvsNP.CNF.ResolutionProof
