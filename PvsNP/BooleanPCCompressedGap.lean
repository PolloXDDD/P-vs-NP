import PvsNP.BooleanPCExplicitRows
import PvsNP.BooleanDegreeLimits
import PvsNP.BooleanRefutationLower

/-! The explicit-row lower bound must not be confused with a lower
bound on the compressed instruction count. Even a two-instruction
accepted certificate can produce exponentially many monomials. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open ParityProjection (words words_length words_nodup word_length)

theorem wide_false_coefficient {n : Nat} {s : Bits} (len : s.length=n) :
    coefficient s (clauseFalse n (wideClause n))=(-1:Int)^(s.count true) := by
  rw [coefficient_mobius (len.symm ▸ fits_clause_false n (wideClause n))]
  have e : mobius s (fun a => eval a (clauseFalse n (wideClause n)))=
      mobius s (fun a => indicator (!(a.any id))) := by
    apply mobius_congr
    intro a h
    have al := h.trans len
    have bd : ∀ l∈wideClause a.length,l.index<a.length :=
      fun l hl => wide_bounded a.length _ (by simp [wideFormula]) l hl
    rw [←al,eval_clause_false a _ bd,Refutation.wide_clause_sat]
  rw [e,mobius_delta]

theorem odd_negative_one_pow (k : Nat) : odd ((-1:Int)^k)=true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ,odd_mul,ih]; rfl

theorem wide_false_support {n : Nat} {s : Bits} (len : s.length=n) :
    s∈(reduce (clauseFalse n (wideClause n))).map Prod.fst := by
  apply Classical.byContradiction
  intro absent
  have no : ∀ t∈reduce (clauseFalse n (wideClause n)),t.1≠s := by
    intro t ht e
    exact absent (List.mem_map.mpr ⟨t,ht,e⟩)
  have z := coefficient_absent no
  have fit := fits_clause_false n (wideClause n)
  have eq := equivalent_coeff (fits_reduce fit) fit (reduce_equiv n _) s len
  rw [z,odd_zero,wide_false_coefficient len,odd_negative_one_pow] at eq
  contradiction

theorem wide_false_exact_size (n : Nat) :
    (reduce (clauseFalse n (wideClause n))).length=2^n := by
  let p := reduce (clauseFalse n (wideClause n))
  let keys := p.map Prod.fst
  have nd : keys.Nodup := by
    unfold keys List.Nodup
    rw [List.pairwise_map]
    exact reduce_unique _
  have sub : words n⊆keys := fun s hs => wide_false_support (word_length hs)
  have rev : keys⊆words n := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    have len := fits_reduce (fits_clause_false n (wideClause n)) t ht
    have mem := InterfaceTable.mem_words t.1
    rwa [len] at mem
  have lo := (words_nodup n).length_le_of_subset sub
  have hi := nd.length_le_of_subset rev
  simp only [keys,List.length_map,words_length] at lo hi
  exact Nat.le_antisymm hi lo

def compressedGapFormula (n : Nat) : Formula := [wideClause n,[]]
def compressedGapSteps : List Step := [.input 0,.input 1]

theorem compressed_gap_bounded (n : Nat) : BooleanPolynomial.Bounded n (compressedGapFormula n) := by
  intro c hc l hl
  simp [compressedGapFormula] at hc
  rcases hc with rfl|rfl
  · exact wide_bounded n _ (by simp [wideFormula]) _ hl
  · contradiction

theorem compressed_gap_replay (n : Nat) :
    replay n n (compressedGapFormula n) compressedGapSteps []=
      some [reduce (clauseFalse n (wideClause n)),constant n 1] := by
  have a := next_input (n := n) (d := n) (f := compressedGapFormula n)
    (rows := []) (i := 0) (c := wideClause n) rfl (by simp [wide_scope])
    (fits_full (fits_reduce (fits_clause_false _ _)))
  have b := next_input (n := n) (d := n) (f := compressedGapFormula n)
    (rows := [reduce (clauseFalse n (wideClause n))]) (i := 1) (c := []) rfl
    (by simp [InterfaceTable.clauseScope]) (fits_full (fits_reduce (fits_clause_false _ _)))
  have e : reduce (clauseFalse n [])=constant n 1 :=
    reduced_constant (fits_clause_false n []) (fun _ _ => rfl)
  rw [e] at b
  simp [compressedGapSteps,replay,a,b]

theorem compressed_gap_checked (n : Nat) :
    Calculus.verify n n (compressedGapFormula n) compressedGapSteps=true := by
  have bd := (Refutation.bounded_check_iff n (compressedGapFormula n)).mpr (compressed_gap_bounded n)
  simp [Calculus.verify,bd,compressed_gap_replay]

/-- Two numbered input instructions, but a replay of size 2^n+1.
This is a witness to the distinction, not a minimum-size lower bound
for this easy unsatisfiable formula. -/
theorem compressed_gap (n : Nat) :
    ∃ rows, compressedGapSteps.length=2 ∧
      Calculus.verify n n (compressedGapFormula n) compressedGapSteps=true ∧
      replay n n (compressedGapFormula n) compressedGapSteps []=some rows ∧
      sparseSize rows=2^n+1 := by
  refine ⟨_,rfl,compressed_gap_checked n,compressed_gap_replay n,?_⟩
  simp [sparseSize,wide_false_exact_size,constant]

theorem compressed_gap_literal_count (n : Nat) :
    literalCount (compressedGapFormula n)=n := by
  simp [literalCount,compressedGapFormula,wideClause]

theorem compressed_gap_code_bound (n : Nat) :
    (formulaCode (compressedGapFormula n)).length+1≤8*(n+1)^2 := by
  have h := formula_length_le (compressedGapFormula n) n (fun l hl => by
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hl
    exact Nat.le_of_lt (compressed_gap_bounded n c hc l hm))
  rw [compressed_gap_literal_count] at h
  change (formulaCode (compressedGapFormula n)).length≤(2*n+4)*n+2 at h
  rw [Nat.add_mul,Nat.mul_assoc] at h
  have rhs : 8*(n+1)^2=8*(n*n)+16*n+8 := by
    rw [Nat.pow_two,Nat.mul_add (n+1) n 1,Nat.mul_one,Nat.add_mul n 1 n,Nat.one_mul]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega
  rw [rhs]
  omega

/-- The materialized row count can exceed any proposed polynomial
in the actual input length even for a fixed two-instruction list. -/
theorem compressed_gap_no_polynomial_replay (b : Bound) :
    ∃ n rows, compressedGapSteps.length=2 ∧
      Calculus.verify n n (compressedGapFormula n) compressedGapSteps=true ∧
      replay n n (compressedGapFormula n) compressedGapSteps []=some rows ∧
      b.atSize (formulaCode (compressedGapFormula n)).length<sparseSize rows := by
  obtain ⟨t,ht⟩ := DecisionDiagram.Grid.exp_beats_affine (2*b.k) (b.c+5*b.k)
  let n := 2^t
  have np : 1≤n := Nat.one_le_pow _ _ (by decide)
  have h := compressed_gap_code_bound n
  have add : n+1≤2*n := by omega
  have e := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left add 2)
  have code : (formulaCode (compressedGapFormula n)).length+1≤2^(2*t+5) := by
    have eq : 8*(2*n)^2=2^(2*t+5) := by
      calc
        _ = 2^3*(2^1*2^t)^2 := rfl
        _ = 2^(2*t+5) := by
          rw [←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add]
          congr 1
          omega
    exact Nat.le_trans h (eq ▸ e)
  have le := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self : b.c<2^b.c))
    (Nat.pow_le_pow_left code b.k)
  rw [←Nat.pow_mul,←Nat.pow_add] at le
  have exp : b.c+(2*t+5)*b.k=2*b.k*t+(b.c+5*b.k) := by
    rw [Nat.add_mul]
    have e' : 2*t*b.k=2*b.k*t := by ac_rfl
    rw [e']
    omega
  rw [exp] at le
  obtain ⟨rows,steps,verified,run,size⟩ := compressed_gap n
  refine ⟨n,rows,steps,verified,run,?_⟩
  rw [size]
  have lt := Nat.pow_lt_pow_right (by decide : 1<2) ht
  have strict := Nat.lt_of_le_of_lt le lt
  exact Nat.lt_trans strict (Nat.lt_succ_self (2^n))

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
