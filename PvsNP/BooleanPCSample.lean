import PvsNP.BooleanPCIncidence
import PvsNP.BooleanPCMonomialOrder

/-! Finite model for random width-three CNFs. Each literal draw
chooses its variable and sign independently, with replacement.
Repeated indices are permitted; the earlier incidence argument
counts at most three distinct variables per clause. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open FiniteSampling
open ParityProjection (words words_length)

def literalPool (n : Nat) : List Literal :=
  (List.range n).flatMap fun i => [⟨i,false⟩,⟨i,true⟩]

def clausePool (n : Nat) : List Clause := tuples (literalPool n) 3

def formulaPool (n m : Nat) : List Formula := tuples (clausePool n) m

theorem literal_pool_length (n : Nat) : (literalPool n).length=2*n := by
  simp [literalPool,List.length_flatMap,sum_const,Nat.mul_comm]

theorem literal_pool_mem {n : Nat} {l : Literal} :
    l∈literalPool n ↔ l.index<n := by
  rcases l with ⟨i,b⟩
  cases b <;> simp [literalPool,List.mem_flatMap]

theorem clause_pool_mem {n : Nat} {c : Clause} :
    c∈clausePool n ↔ c.length=3 ∧ ∀ l∈c,l.index<n := by
  rw [clausePool,tuple_mem]
  simp [literal_pool_mem]

theorem formula_pool_mem {n m : Nat} {f : Formula} :
    f∈formulaPool n m ↔ f.length=m ∧ (∀ c∈f,c.length=3) ∧ BooleanPolynomial.Bounded n f := by
  rw [formulaPool,tuple_mem]
  constructor
  · rintro ⟨len,mem⟩
    exact ⟨len,fun c hc => (clause_pool_mem.mp (mem c hc)).1,
      fun c hc => (clause_pool_mem.mp (mem c hc)).2⟩
  · rintro ⟨len,width,bd⟩
    exact ⟨len,fun c hc => clause_pool_mem.mpr ⟨width c hc,bd c hc⟩⟩

theorem clause_pool_length (n : Nat) : (clausePool n).length=8*n^3 := by
  rw [clausePool,tuple_length,literal_pool_length,Nat.mul_pow]

theorem formula_pool_length (n m : Nat) :
    (formulaPool n m).length=(8*n^3)^m := by
  rw [formulaPool,tuple_length,clause_pool_length]

theorem false_literal_pool_length (n : Nat) (a : Bits) :
    ((literalPool n).filter fun l => !litSat a l).length=n := by
  have unit (i : Nat) :
      ([⟨i,false⟩,⟨i,true⟩] : List Literal).filter (fun l => !litSat a l) =
        [⟨i, !(a[i]?.getD false)⟩] := by
    cases h : a[i]?.getD false <;> simp [litSat,h]
  unfold literalPool
  rw [List.filter_flatMap,List.length_flatMap]
  have eq : ((List.range n).map fun i =>
      (([⟨i,false⟩,⟨i,true⟩] : List Literal).filter (fun l => !litSat a l)).length)=
      (List.range n).map (fun _ => 1) := by
    apply List.map_congr_left
    intro i _
    rw [unit i]
    rfl
  rw [eq,sum_const]
  simp

theorem not_any_all {α : Type} (xs : List α) (p : α → Bool) :
    (!(xs.any p))=xs.all (fun x => !p x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons,List.all_cons]
    cases b : p x <;> cases c : xs.any p <;> simp [c] at ih ⊢ <;> exact ih

theorem false_clause_pool_length (n : Nat) (a : Bits) :
    ((clausePool n).filter fun c => !clauseSat a c).length=n^3 := by
  have e : ((clausePool n).filter fun c => !clauseSat a c)=
      (tuples (literalPool n) 3).filter (fun c => c.all fun l => !litSat a l) := by
    apply List.filter_congr
    intro c _
    exact not_any_all c (litSat a)
  rw [e,count_all_tuples,false_literal_pool_length]

theorem true_clause_pool_length (n : Nat) (a : Bits) :
    ((clausePool n).filter (clauseSat a)).length=7*n^3 := by
  have e := filter_not_length (clausePool n) (clauseSat a)
  rw [false_clause_pool_length,clause_pool_length] at e
  omega

theorem true_formula_pool_length (n m : Nat) (a : Bits) :
    ((formulaPool n m).filter (formulaSat a)).length=(7*n^3)^m := by
  change ((tuples (clausePool n) m).filter fun f => f.all (clauseSat a)).length=_
  rw [count_all_tuples,true_clause_pool_length]

def sampledSat (n : Nat) (f : Formula) : Bool :=
  (words n).any fun a => formulaSat a f

theorem sampled_sat_iff {n : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f) :
    sampledSat n f=true ↔ Satisfiable f := by
  rw [bounded_sat bd]
  constructor
  · intro h
    obtain ⟨a,am,sat⟩ := List.any_eq_true.mp h
    exact ⟨a,ParityProjection.word_length am,sat⟩
  · rintro ⟨a,al,sat⟩
    exact List.any_eq_true.mpr ⟨a,cube_member al,sat⟩

theorem satisfiable_sample_bound (n m : Nat) :
    ((formulaPool n m).filter (sampledSat n)).length≤2^n*(7*n^3)^m := by
  have b := filter_any_le (formulaPool n m) (words n) (fun a f => formulaSat a f)
  change ((formulaPool n m).filter (sampledSat n)).length≤_ at b
  have e : ((words n).map fun a => ((formulaPool n m).filter (formulaSat a)).length)=
      (words n).map (fun _ => (7*n^3)^m) := by
    apply List.map_congr_left
    intro a _
    exact true_formula_pool_length n m a
  rw [e,sum_const,words_length] at b
  exact b

/-- At density six the fixed-assignment union bound is already
strictly below the entire finite sample space. -/
theorem satisfiable_sample_strict (n : Nat) (pos : 0<n) :
    ((formulaPool n (6*n)).filter (sampledSat n)).length<(formulaPool n (6*n)).length := by
  apply Nat.lt_of_le_of_lt (satisfiable_sample_bound n (6*n))
  rw [formula_pool_length,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
  apply Nat.pow_lt_pow_left _ (by omega)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right (by decide)
  exact Nat.pow_pos (Nat.pow_pos pos)

theorem exists_unsat_sample (n : Nat) (pos : 0<n) :
    ∃ f, f∈formulaPool n (6*n) ∧ ¬Satisfiable f := by
  apply Classical.byContradiction
  intro no
  have all : ∀ f∈formulaPool n (6*n),sampledSat n f=true := by
    intro f hf
    have bd := (formula_pool_mem.mp hf).2.2
    apply (sampled_sat_iff bd).mpr
    apply Classical.byContradiction
    intro unsat
    exact no ⟨f,hf,unsat⟩
  have e := List.filter_eq_self.mpr all
  have lt := satisfiable_sample_strict n pos
  rw [e] at lt
  omega

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
