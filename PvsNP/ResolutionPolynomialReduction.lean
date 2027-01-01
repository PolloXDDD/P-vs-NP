import PvsNP.ResolutionXorMultiplicity

/-! Exact comparison of the actual polynomial-calculus reduction and
the XOR normalization of explicit coefficient words. The key map may
even identify different masks: parity of each entire fiber is
preserved, so no injectivity or enumeration of assignments is needed. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly Term Fits coefficient merge Unique)
open BooleanPolynomial.Calculus (reduce)
open BooleanPolynomial.Degree (odd odd_add odd_mul odd_zero odd_one linear_merge)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def oddTerms (p : Poly) : Poly := p.filter fun t => odd t.2

def polynomialWord (key : Bits→Nat) (p : Poly) : List Nat :=
  (oddTerms p).map fun t => key t.1

theorem polynomial_word_length (key : Bits→Nat) (p : Poly) :
    (polynomialWord key p).length≤p.length := by
  simp only [polynomialWord,List.length_map,oddTerms]
  exact List.length_filter_le _ _

theorem polynomial_word_append (key : Bits→Nat) (p q : Poly) :
    polynomialWord key (p++q)=polynomialWord key p++polynomialWord key q := by
  simp [polynomialWord,oddTerms,List.filter_append]

theorem occurrence_polynomial_word (key : Bits→Nat) (a : Nat) (p : Poly) :
    occurrenceParity a (polynomialWord key p)=odd (BooleanPolynomial.Degree.linear (fun s => a==key s) p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rw [BooleanPolynomial.Degree.linear,odd_add,odd_mul]
    cases h : odd t.2 <;> cases e : (a==key t.1) <;>
      simp [polynomialWord,oddTerms,h,e,indicator,odd_zero,odd_one,occurrenceParity,
        ← ih]

/-- The actual merge/filter/map implementation of reduce preserves
every arbitrary linear parity functional, not just evaluation of
monomials under Boolean assignments. -/
theorem odd_linear_reduce_list (f : Bits→Bool) (p : Poly) :
    odd (BooleanPolynomial.Degree.linear f ((oddTerms p).map fun t => (t.1,1)))=odd (BooleanPolynomial.Degree.linear f p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rw [BooleanPolynomial.Degree.linear,odd_add,odd_mul]
    cases h : odd t.2 <;> cases e : f t.1 <;>
      simp [oddTerms,h,e,indicator,BooleanPolynomial.Degree.linear,odd_add,odd_zero,odd_one,← ih]

theorem odd_linear_reduce (f : Bits→Bool) (p : Poly) :
    odd (BooleanPolynomial.Degree.linear f (reduce p))=odd (BooleanPolynomial.Degree.linear f p) := by
  change odd (BooleanPolynomial.Degree.linear f ((oddTerms (merge p)).map fun t => (t.1,1)))=_
  rw [odd_linear_reduce_list,linear_merge]

theorem polynomial_word_reduce (key : Bits→Nat) (p : Poly) :
    normalizeFactors true (polynomialWord key (reduce p)) =
      normalizeFactors true (polynomialWord key p) := by
  apply normalize_xor_eq
  intro a
  rw [occurrence_polynomial_word,occurrence_polynomial_word,odd_linear_reduce]

theorem linear_coefficient (s : Bits) (p : Poly) :
    BooleanPolynomial.Degree.linear (fun t => t==s) p=coefficient s p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    by_cases e : t.1=s <;> simp [BooleanPolynomial.Degree.linear,coefficient,e,indicator,ih]

theorem odd_coefficient_reduce (s : Bits) (p : Poly) :
    odd (coefficient s (reduce p))=odd (coefficient s p) := by
  rw [← linear_coefficient s (reduce p),← linear_coefficient s p,odd_linear_reduce]

theorem reduce_support_iff (s : Bits) (p : Poly) :
    (s,1)∈reduce p ↔ odd (coefficient s p)=true := by
  constructor
  · intro h
    rw [← odd_coefficient_reduce s p,
      BooleanPolynomial.coefficient_unique (BooleanPolynomial.Calculus.reduce_unique p) h]
    rfl
  · intro h
    by_cases hn : (s,1)∈reduce p
    · exact hn
    · have absent : ∀ t∈reduce p,t.1≠s := by
        intro t ht eq
        have e := BooleanPolynomial.Calculus.reduce_one ht
        have pair : t=(s,1) := Prod.ext eq e
        exact hn (pair ▸ ht)
      rw [← odd_coefficient_reduce s p,BooleanPolynomial.coefficient_absent absent] at h
      contradiction

/-- The word equality is also compatible with the actual addition
row semantics (raw concatenation followed by reduce). -/
theorem polynomial_add_word (key : Bits→Nat) (p q : Poly) :
    normalizeFactors true (polynomialWord key (reduce (p++q))) =
      normalizeFactors true (polynomialWord key p++polynomialWord key q) := by
  rw [polynomial_word_reduce,polynomial_word_append]

end PvsNP.CNF.ResolutionProof
