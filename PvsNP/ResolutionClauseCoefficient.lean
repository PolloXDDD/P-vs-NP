import PvsNP.ResolutionComplementEquality

/-! The exact polynomial clause constructor uses integer
normalization and left multiplication. Connect it to the
modulo-two right-multiplication circuits by coefficient identity,
not by an additional semantic inference rule. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly Term coefficient eval mul literalFalse clauseFalse)
open PvsNP.CircuitCNF (constraints WellFormed)
open BooleanPolynomial.Calculus (reduce Equivalent equivalent_coeff fits_reduce reduce_one reduce_unique)
open BooleanPolynomial.Degree (odd odd_mul)

theorem reduce_nodup (p : Poly) : (reduce p).Nodup :=
  List.Pairwise.imp (fun h eq => h (congrArg Prod.fst eq)) (reduce_unique p)

theorem equivalent_reduce_perm {n : Nat} {p q : Poly}
    (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q) (eq : Equivalent n p q) : (reduce p).Perm (reduce q) := by
  apply (List.perm_ext_iff_of_nodup (reduce_nodup _) (reduce_nodup _)).mpr
  intro t
  constructor
  · intro ht
    have one := reduce_one ht
    have len := fits_reduce hp t ht
    have e := equivalent_coeff hp hq eq t.1 len
    have pair : t=(t.1,1) := Prod.ext rfl one
    rw [pair] at ht ⊢
    apply (reduce_support_iff _ _).mpr
    rw [← e]
    exact (reduce_support_iff _ _).mp ht
  · intro ht
    have one := reduce_one ht
    have len := fits_reduce hq t ht
    have e := equivalent_coeff hp hq eq t.1 len
    have pair : t=(t.1,1) := Prod.ext rfl one
    rw [pair] at ht ⊢
    apply (reduce_support_iff _ _).mpr
    rw [e]
    exact (reduce_support_iff _ _).mp ht

theorem occurrence_perm (a : Nat) {xs ys : List Nat} (p : xs.Perm ys) :
    occurrenceParity a xs=occurrenceParity a ys := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [occurrenceParity,ih]
  | swap x y xs =>
    simp only [occurrenceParity]
    cases a==x <;> cases a==y <;> cases occurrenceParity a xs <;> rfl
  | trans p q ihp ihq => exact ihp.trans ihq

theorem word_perm (key : Bits→Nat) {p q : Poly} (perm : p.Perm q) :
    (polynomialWord key p).Perm (polynomialWord key q) := by
  unfold polynomialWord oddTerms
  exact (perm.filter (fun t : Term => odd t.2)).map (fun t : Term => key t.1)

/-- Arbitrary Boolean-equivalent fixed-width polynomials have
identical coefficient-parity words under every representative map.
The proof uses uniqueness of the reduced coefficient support and
permutation, including noninjective representative maps. -/
theorem polynomial_word_equivalent {n : Nat} {p q : Poly}
    (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q) (eq : Equivalent n p q) (key : Bits→Nat) :
    normalizeFactors true (polynomialWord key p)=normalizeFactors true (polynomialWord key q) := by
  rw [← polynomial_word_reduce key p,← polynomial_word_reduce key q]
  exact normalize_xor_eq (fun a => occurrence_perm a (word_perm key (equivalent_reduce_perm hp hq eq)))

theorem clause_product_equivalent (n : Nat) (l : Literal) (c : Clause) :
    Equivalent n (reduce (mul (reduce (clauseFalse n c)) (literalFalse n l)))
      (reduce (clauseFalse n (l::c))) := by
  intro a al
  have cf := BooleanPolynomial.fits_clause_false n c
  have lf := BooleanPolynomial.fits_literal n l
  have cfa : BooleanPolynomial.Fits a.length (clauseFalse n c) := al.symm ▸ cf
  have lfa : BooleanPolynomial.Fits a.length (literalFalse n l) := al.symm ▸ lf
  rw [BooleanPolynomial.Calculus.odd_reduce,BooleanPolynomial.eval_mul (fits_reduce cfa) lfa,odd_mul,
    BooleanPolynomial.Calculus.odd_reduce,BooleanPolynomial.Calculus.odd_reduce,clauseFalse,
    BooleanPolynomial.eval_normalize,BooleanPolynomial.eval_mul lfa cfa,odd_mul]
  -- Multiplication of Boolean coefficients is commutative.
  cases odd (eval a (clauseFalse n c)) <;> cases odd (eval a (literalFalse n l)) <;> rfl

theorem clause_product_word (n : Nat) (l : Literal) (c : Clause) (key : Bits→Nat) :
    normalizeFactors true (polynomialWord key
      (reduce (mul (reduce (clauseFalse n c)) (literalFalse n l))))=
    normalizeFactors true (polynomialWord key (reduce (clauseFalse n (l::c)))) :=
  polynomial_word_equivalent
    (fits_reduce (BooleanPolynomial.fits_mul (fits_reduce (BooleanPolynomial.fits_clause_false n c))
      (BooleanPolynomial.fits_literal n l)))
    (fits_reduce (BooleanPolynomial.fits_clause_false n (l::c)))
    (clause_product_equivalent n l c) key

theorem allocated_row_target_equality {db : Formula} {n fresh : Nat} {p r : Poly} {a : RowWires}
    (le : n≤fresh) (resultFit : BooleanPolynomial.Fits n r)
    (same : ∀ key : Bits→Nat,normalizeFactors true (polynomialWord key r)=normalizeFactors true (polynomialWord key p))
    (old : a.Covered db n p) (earlier : a.Earlier fresh) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed fresh gs ∧
      gs.length≤reduceRowGateCost n p.length r.length ∧
      (allocatedRow fresh r).Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤polynomialCompareCost n p.length r.length ∧
        (allocatedRow fresh r).Covered out n r ∧
        WireEq out a.output (allocatedRow fresh r).output := by
  let result := allocatedRow fresh r
  let base := rowGates fresh r
  let next := fresh+base.length
  let mid := db++constraints fresh base
  let ms := a.plans++result.plans
  have oldInc : ∀ c∈db,c∈mid := fun c hc => List.mem_append_left _ hc
  have rowInc : ∀ c∈constraints fresh base,c∈mid := fun c hc => List.mem_append_right _ hc
  have old' := old.extend oldInc
  have target : result.Covered mid n r := allocated_row_covered resultFit rowInc
  have valid : ∀ m∈ms,m.Valid mid n := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · exact old'.2.1 m h
    · exact target.2.1 m h
  have past : result.Earlier next := allocated_row_earlier fresh r
  have refs : ∀ m∈ms,m.output<next := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · exact Nat.lt_of_lt_of_le (earlier.2 m h) (by unfold next; omega)
    · exact past.2 m h
  obtain ⟨extra,ew,el,eq⟩ := allocated_aligned_comparison (start := next) valid
    (fun m hm => List.mem_append_left result.plans hm)
    (fun m hm => List.mem_append_right a.plans hm) refs old'.2.2 target.2.2 old'.1 target.1 same
  let full := mid++constraints next extra
  have midInc : ∀ c∈mid,c∈full := fun c hc => List.mem_append_left _ hc
  obtain ⟨ss,out,ok,count,relation⟩ := eq
  have targetFinal := target.extend (fun c hc => run_subset ok c (midInc c hc))
  refine ⟨base++extra,BooleanPolynomial.Calculus.Closure.wf_append (row_gates_wf le resultFit) ew,
    ?_,?_,ss,out,?_,count,⟨targetFinal,relation⟩⟩
  · have g := row_gates_length (start := fresh) resultFit
    change base.length≤(n+2)*r.length+1 at g
    rw [List.length_append]
    unfold reduceRowGateCost
    omega
  · apply past.mono
    change fresh+base.length≤fresh+(base++extra).length
    rw [List.length_append]
    omega
  · change run (db++constraints fresh (base++extra)) ss=some out
    rw [ExtendedResolution.constraints_append,← List.append_assoc]
    exact ok

end PvsNP.CNF.ResolutionProof
