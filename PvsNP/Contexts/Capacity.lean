import PvsNP.Contexts.Pieces

/-!
A family of rows with at most m pieces and total row length at
most n supports at most O(n / log(4+n/m)) bits of distinguishable
data. The inserted contexts have no length bound. Linear payload
at a fixed rate requires linearly many pieces.
-/
set_option autoImplicit false
namespace PvsNP.Contexts
open CNF

theorem log_overhead (l : Nat) : (l+2)*l ≤ 5 * 2^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    cases l with
    | zero => decide
    | succ l =>
      rw [Nat.pow_succ 2 (l+1)]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at ih ⊢
      omega

theorem Book.cost_bound {B : Nat} (a : Book B) :
    (a.cost+1) * (B+4).log2 ≤ 6160 * (B+4) := by
  have big := Nat.log2_self_le (by omega : B+4 ≠ 0)
  have h := Nat.le_trans (log_overhead (B+4).log2) (Nat.mul_le_mul_left 5 big)
  have one := Nat.log2_le_self (B+4)
  have budget := a.budget
  rw [cost,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm (3*a.d) 4,
    Nat.mul_right_comm (_+2) 3,Nat.mul_assoc 3 a.d]
  omega

/-- For a single piece either side of the piece may vary with the
    pair being distinguished. -/
theorem internal {I : Type} {n b : Nat} (is : List I) (nd : is.Nodup) (x : I → Bits)
    (length : ∀ i ∈ is, (x i).length ≤ n)
    (distinct : ∀ i ∈ is, ∀ j ∈ is, i ≠ j → ¬ Equivalent (x i) (x j))
    (size : 2^b ≤ is.length) : b * (n+4).log2 ≤ 6160 * (n+4) := by
  obtain ⟨a⟩ := book_exists n
  have inj : ∀ i ∈ is, ∀ j ∈ is, a.inspect 3 (x i) = a.inspect 3 (x j) → i = j := by
    intro i hi j hj eq
    exact Classical.byContradiction fun ne => distinct i hi j hj ne
      (chain_across (a.inspect_read (length i hi) (length j hj) 3 eq)).equivalent
  have count := Cumulative.short_count is nd _ inj (a.cost+1) (fun i hi => by
    rw [a.code_length (length i hi)]
    omega)
  have le : b ≤ a.cost+1 := Nat.le_of_not_gt fun gt =>
    Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) gt) (Nat.le_trans size count)
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) a.cost_bound

theorem budget {n m : Nat} (hm : 0 < m) (fit : m ≤ n) (a : Book (n/m)) :
    ((a.cost+1) * (n/(n/m) + m) + 1) * (n/m+4).log2 ≤ 65536*n := by
  let B := n/m
  have hb : 1 ≤ B := (Nat.le_div_iff_mul_le hm).mpr (by simpa using fit)
  have block : B * (n/B + m) ≤ 2*n := by
    rw [Nat.mul_add]
    have := Nat.mul_div_le n B
    have rem : B*m ≤ n := Nat.div_mul_le_self n m
    omega
  have large := Nat.mul_le_mul_right (n/B + m) (show B+4 ≤ 5*B by omega)
  rw [Nat.mul_assoc] at large
  have sum : (B+4) * (n/B + m) ≤ 10*n := by omega
  have overhead : (B+4).log2 ≤ 5*n :=
    Nat.le_trans (Nat.log2_le_self _) (by have := Nat.div_le_self n m; unfold B at *; omega)
  have cost := Nat.mul_le_mul_right (n/B + m) a.cost_bound
  rw [Nat.mul_assoc 6160] at cost
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm]
  unfold B at *
  omega

/-- A uniform upper bound for arbitrarily placed pieces. -/
theorem upper {I : Type} {n m b : Nat} (hm : 0 < m) (fit : m ≤ n)
    (is : List I) (nd : is.Nodup) (row : I → List Bits)
    (pieces : ∀ i ∈ is, (row i).length ≤ m)
    (length : ∀ i ∈ is, (row i).flatten.length ≤ n)
    (distinct : ∀ i ∈ is, ∀ j ∈ is, i ≠ j → Apart (row i) (row j))
    (size : 2^b ≤ is.length) : b * (n/m+4).log2 ≤ 65536*n := by
  obtain ⟨a⟩ := book_exists (n/m)
  have hb : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using fit)
  let d := (a.cost+1) * (n/(n/m)+m) + 1
  have inj : ∀ i ∈ is, ∀ j ∈ is, a.row hb (row i) = a.row hb (row j) → i = j := by
    intro i hi j hj eq
    exact Classical.byContradiction fun ne => a.inseparable hb eq (distinct i hi j hj ne)
  have count := Cumulative.short_count is nd _ inj d (fun i hi => Nat.lt_succ_of_le
    (Nat.le_trans (a.row_size hb _) (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.div_le_div_right (length i hi)) (pieces i hi)))))
  have le : b ≤ d := Nat.le_of_not_gt fun gt =>
    Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) gt) (Nat.le_trans size count)
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) (budget hm fit a)

/-- A finite, explicit implication for every positive information rate. -/
theorem rate_limit {n m b C : Nat} (hm : 0 < m) (bp : 0 < b)
    (capacity : b * (n/m+4).log2 ≤ 65536*n) (rate : n ≤ C*b) :
    n < 2^(65536*C+1)*m := by
  have le := Nat.le_trans capacity (Nat.mul_le_mul_left _ rate)
  rw [←Nat.mul_assoc,Nat.mul_comm _ b] at le
  have small := Nat.le_of_mul_le_mul_left le bp
  have high := (Nat.log2_lt (Nat.succ_ne_zero (n/m+3))).mp (Nat.lt_succ_of_le small)
  exact (Nat.div_lt_iff_lt_mul hm).mp (by omega)

/-- Opposite crossed labels in either orientation suffice. -/
theorem fooling_limit {I : Type} {n m b : Nat} (hm : 0 < m) (fit : m ≤ n)
    (is : List I) (nd : is.Nodup) (row context : I → List Bits)
    (pieces : ∀ i ∈ is, (row i).length ≤ m)
    (length : ∀ i ∈ is, (row i).flatten.length ≤ n)
    (label : Prop) (diag : ∀ i ∈ is, LanguageOfCNF (weave (row i) (context i)) ↔ label)
    (cross : ∀ i ∈ is, ∀ j ∈ is, i ≠ j →
      (LanguageOfCNF (weave (row i) (context j)) ↔ ¬label) ∨
      (LanguageOfCNF (weave (row j) (context i)) ↔ ¬label))
    (size : 2^b ≤ is.length) : b * (n/m+4).log2 ≤ 65536*n := by
  refine upper hm fit is nd row pieces length ?_ size
  intro i hi j hj ne
  rcases cross i hi j hj ne with bad | bad
  · refine ⟨context j,?_⟩
    rw [bad,diag j hj]
    by_cases h : label <;> simp [h]
  · refine ⟨context i,?_⟩
    rw [bad,diag i hi]
    by_cases h : label <;> simp [h]

end PvsNP.Contexts
