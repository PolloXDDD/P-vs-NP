import PvsNP.ResolutionPolynomialReduction

/-! Relate the literal registry words of actual allocated monomial
plans to the odd-coefficient words of the real polynomial calculus.
This discharges canonical-equality premises of the registry comparison
for normalization and for raw polynomial addition. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open BooleanPolynomial.Calculus (reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def supportWire (ms : List MonomialPlan) (s : List Nat) : Nat :=
  ((selectMonomial s ms).map MonomialPlan.output).getD 0

theorem registry_word_support {ms xs : List MonomialPlan}
    (inc : ∀ m∈xs,m∈ms) :
    registryWord ms xs=(xs.map MonomialPlan.support).map (supportWire ms) := by
  unfold registryWord monomialOutputs representatives
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro m hm
  obtain ⟨r,hr⟩ := select_monomial_exists (inc m hm)
  simp [representative,supportWire,hr]

/-- Each explicitly written odd term has an actual monomial plan,
whose canonical variable indices agree with the term's support mask.
Even coefficient terms need no wire, including negative even terms. -/
def RowAlignment (p : Poly) (xs : List MonomialPlan) : Prop :=
  xs.map MonomialPlan.support=(oddTerms p).map (fun t => maskFactors 0 t.1)

theorem aligned_word {ms xs : List MonomialPlan} {p : Poly}
    (inc : ∀ m∈xs,m∈ms) (aligned : RowAlignment p xs) :
    registryWord ms xs=polynomialWord (fun s => supportWire ms (maskFactors 0 s)) p := by
  rw [registry_word_support inc]
  unfold RowAlignment at aligned
  rw [aligned,List.map_map]
  rfl

theorem aligned_length {p : Poly} {xs : List MonomialPlan} (h : RowAlignment p xs) :
    xs.length≤p.length := by
  have e := congrArg List.length h
  simp only [List.length_map] at e
  rw [e]
  exact List.length_filter_le _ _

theorem aligned_reduce_words {ms xs ys : List MonomialPlan} {p : Poly}
    (lx : ∀ m∈xs,m∈ms) (ly : ∀ m∈ys,m∈ms)
    (hx : RowAlignment p xs) (hy : RowAlignment (reduce p) ys) :
    normalizeFactors true (registryWord ms xs)=normalizeFactors true (registryWord ms ys) := by
  rw [aligned_word lx hx,aligned_word ly hy,polynomial_word_reduce]

theorem aligned_append {p q : Poly} {xs ys : List MonomialPlan}
    (hx : RowAlignment p xs) (hy : RowAlignment q ys) : RowAlignment (p++q) (xs++ys) := by
  unfold RowAlignment at *
  rw [List.map_append,hx,hy]
  simp [oddTerms,List.filter_append]

theorem word_gate_bound_mono {a b : Nat} (h : a≤b) : wordGateBound a≤wordGateBound b := by
  have sq := Nat.pow_le_pow_left h 2
  unfold wordGateBound
  apply Nat.mul_le_mul <;> omega

theorem replace_cost_mono {K a b : Nat} (h : a≤b) : replaceCost K a≤replaceCost K b := by
  have p := Nat.mul_le_mul_left K h
  have q := Nat.mul_le_mul_left binaryRuleCost h
  unfold replaceCost
  omega

theorem polynomial_compare_cost_mono {L a b c d : Nat} (ha : a≤c) (hb : b≤d) :
    polynomialCompareCost L a b≤polynomialCompareCost L c d := by
  have l := replace_cost_mono (K := compareCost L L) ha
  have r := replace_cost_mono (K := compareCost L L) hb
  have x := compare_cost_mono ha hb
  unfold polynomialCompareCost
  omega

/-- A coefficient-word equality for every representative-key map
suffices to discharge the actual registry comparison. This remains
a syntactic parity comparison, not a free semantic-equivalence rule. -/
theorem allocated_aligned_comparison {db : Formula} {L start u v : Nat}
    {ms xs ys : List MonomialPlan} {p q : Poly}
    (valid : ∀ m∈ms,m.Valid db L) (lx : ∀ m∈xs,m∈ms) (ly : ∀ m∈ys,m∈ms)
    (fit : ∀ m∈ms,m.output<start)
    (lb : BlockRows db true u (monomialOutputs xs))
    (rb : BlockRows db true v (monomialOutputs ys))
    (hx : RowAlignment p xs) (hy : RowAlignment q ys)
    (same : ∀ key : Bits→Nat,normalizeFactors true (polynomialWord key q)=
      normalizeFactors true (polynomialWord key p)) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed start gs ∧
      gs.length≤wordGateBound p.length+wordGateBound q.length ∧
      EqProof (db++constraints start gs)
        (blockOutput u (monomialOutputs xs)) (blockOutput v (monomialOutputs ys))
        (polynomialCompareCost L p.length q.length) := by
  have eq : normalizeFactors true (registryWord ms xs)=normalizeFactors true (registryWord ms ys) := by
    rw [aligned_word lx hx,aligned_word ly hy,same]
  obtain ⟨gs,wf,len,proof⟩ := allocate_registry_comparison valid lx ly fit lb rb eq
  have l := aligned_length hx
  have r := aligned_length hy
  exact ⟨gs,wf,Nat.le_trans len (Nat.add_le_add (word_gate_bound_mono l) (word_gate_bound_mono r)),
    eq_proof_weaken proof (polynomial_compare_cost_mono l r)⟩

/-- The unreduced and reduced explicit polynomial rows have equal
output wires by an actual numbered proof, once the given original
row and monomial blocks are covered. No canonical representative
equality is assumed: it is derived from the actual reduce code.

Both bounds use explicit term counts, not the compressed source
instruction count. The fresh extension is just representative XOR
normalization gates; the existing monomial blocks are not charged
a second time. -/
theorem allocated_reduce_comparison {db : Formula} {L start u v : Nat}
    {ms xs ys : List MonomialPlan} {p : Poly}
    (valid : ∀ m∈ms,m.Valid db L) (lx : ∀ m∈xs,m∈ms) (ly : ∀ m∈ys,m∈ms)
    (fit : ∀ m∈ms,m.output<start)
    (lb : BlockRows db true u (monomialOutputs xs))
    (rb : BlockRows db true v (monomialOutputs ys))
    (hx : RowAlignment p xs) (hy : RowAlignment (reduce p) ys) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed start gs ∧
      gs.length≤wordGateBound p.length+wordGateBound (reduce p).length ∧
      EqProof (db++constraints start gs)
        (blockOutput u (monomialOutputs xs)) (blockOutput v (monomialOutputs ys))
        (polynomialCompareCost L p.length (reduce p).length) := by
  exact allocated_aligned_comparison valid lx ly fit lb rb hx hy
    (fun key => polynomial_word_reduce key p)

/-- Explicit addition followed by the real reduce implementation:
the source is the XOR block of the concatenated odd terms of both
operands, and the target is the reduced row. The proof does not
yet distribute two already named operand XOR outputs into this
concatenated block; that is a separate accumulator lemma. -/
theorem allocated_add_comparison {db : Formula} {L start u v : Nat}
    {ms xs ys zs : List MonomialPlan} {p q : Poly}
    (valid : ∀ m∈ms,m.Valid db L)
    (lx : ∀ m∈xs,m∈ms) (ly : ∀ m∈ys,m∈ms) (lz : ∀ m∈zs,m∈ms)
    (fit : ∀ m∈ms,m.output<start)
    (lb : BlockRows db true u (monomialOutputs (xs++ys)))
    (rb : BlockRows db true v (monomialOutputs zs))
    (hx : RowAlignment p xs) (hy : RowAlignment q ys)
    (hz : RowAlignment (reduce (p++q)) zs) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed start gs ∧
      gs.length≤wordGateBound (p.length+q.length)+wordGateBound (reduce (p++q)).length ∧
      EqProof (db++constraints start gs)
        (blockOutput u (monomialOutputs (xs++ys))) (blockOutput v (monomialOutputs zs))
        (polynomialCompareCost L (p.length+q.length) (reduce (p++q)).length) := by
  have inc : ∀ m∈xs++ys,m∈ms := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · exact lx m h
    · exact ly m h
  simpa only [List.length_append] using
    allocated_reduce_comparison valid inc lz fit lb rb (aligned_append hx hy) hz

end PvsNP.CNF.ResolutionProof
