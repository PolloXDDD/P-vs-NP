import PvsNP.ResolutionNormalizationProof

/-! A factor label can be changed only after a genuine proof of wire
equality. Collect independently numbered proofs into one database,
then propagate the equalities through the actual accumulator gates. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints WellFormed)

def FactorPairs (R : Nat→Nat→Prop) : List Nat→List Nat→Prop
  | [],[] => True
  | x::xs,y::ys => R x y ∧ FactorPairs R xs ys
  | _,_ => False

theorem factor_pairs_map {R S : Nat→Nat→Prop} {xs ys : List Nat}
    (h : FactorPairs R xs ys) (imp : ∀ x y,R x y→S x y) : FactorPairs S xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons x xs ih =>
    cases ys with
    | nil => exact h
    | cons y ys => exact ⟨imp x y h.1,ih h.2⟩

theorem factor_pairs_length {R : Nat→Nat→Prop} {xs ys : List Nat}
    (h : FactorPairs R xs ys) : xs.length=ys.length := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys => simp [ih h.2]

theorem factor_pairs_named {db : Formula} {u v : Nat} {xs ys : List Nat}
    (h : FactorPairs (WireEq db) xs ys) :
    ChainFactorsEq db (namedChain u xs) (namedChain v ys) := by
  induction xs generalizing ys u v with
  | nil => cases ys <;> exact h
  | cons x xs ih =>
    cases ys with
    | nil => exact h
    | cons y ys => exact ⟨h.1,ih h.2⟩

/-- Independent proofs may use entirely different local row numbers.
Embedding and chronological append collect them without transitivity
or a further proof-length charge. -/
theorem collect_factor_proofs {db : Formula} {K : Nat} {xs ys : List Nat}
    (h : FactorPairs (fun x y => EqProof db x y K) xs ys) :
    ∃ ss out,run db ss=some out ∧ ss.length≤K*xs.length ∧
      FactorPairs (WireEq out) xs ys := by
  induction xs generalizing ys db with
  | nil =>
    cases ys with
    | nil => exact ⟨[],db,rfl,by simp,trivial⟩
    | cons y ys => exact False.elim h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      obtain ⟨ps,next,ok,len,eq⟩ := h.1
      have inc := run_subset ok
      have rest := factor_pairs_map h.2 (fun _ _ q => eq_proof_embed q inc)
      obtain ⟨qs,out,check,bound,pairs⟩ := ih rest
      refine ⟨ps++qs,out,?_,?_,⟨eq.extend (run_subset check),pairs⟩⟩
      · rw [run_append,ok]
        exact check
      · rw [List.length_append,List.length_cons,Nat.mul_succ]
        omega

theorem block_rows_extend {db out : Formula} {p : Bool} {u : Nat} {xs : List Nat}
    (h : BlockRows db p u xs) (inc : ∀ c∈db,c∈out) : BlockRows out p u xs :=
  ⟨h.1.extend inc,chain_rows_extend h.2 inc⟩

theorem block_pair_congruence {db : Formula} {p : Bool} {u v : Nat} {xs ys : List Nat}
    (left : BlockRows db p u xs) (right : BlockRows db p v ys)
    (pairs : FactorPairs (WireEq db) xs ys) :
    EqProof db (blockOutput u xs) (blockOutput v ys)
      (2*localSteps 2 2+binaryRuleCost*xs.length) := by
  obtain ⟨ps,next,ok,len,eq⟩ := compose_equal_pins left.1 right.1
  have inc := run_subset ok
  obtain ⟨qs,out,rest,bound,final⟩ := chain_congruence
    (chain_rows_extend left.2 inc) (chain_rows_extend right.2 inc) eq
    (chain_factors_extend (factor_pairs_named pairs) inc)
  refine ⟨ps++qs,out,?_,?_,?_⟩
  · rw [run_append,ok]
    exact rest
  · rw [List.length_append]
    rw [named_chain_length] at bound
    omega
  · simpa only [named_chain_end,blockOutput] using final

def replaceCost (K n : Nat) : Nat := K*n+2*localSteps 2 2+binaryRuleCost*n

/-- All replacements, including repetitions and aliases, are checked
by actual numbered steps. Only already proved factor equalities are
used, and the bound charges each supplied proof once per position. -/
theorem block_replace_proof {db : Formula} {p : Bool} {u v K : Nat} {xs ys : List Nat}
    (left : BlockRows db p u xs) (right : BlockRows db p v ys)
    (pairs : FactorPairs (fun x y => EqProof db x y K) xs ys) :
    EqProof db (blockOutput u xs) (blockOutput v ys) (replaceCost K xs.length) := by
  obtain ⟨ps,next,ok,len,rels⟩ := collect_factor_proofs pairs
  have inc := run_subset ok
  obtain ⟨qs,out,check,bound,eq⟩ := block_pair_congruence
    (block_rows_extend left inc) (block_rows_extend right inc) rels
  refine ⟨ps++qs,out,?_,?_,eq⟩
  · rw [run_append,ok]
    exact check
  · rw [List.length_append]
    unfold replaceCost
    omega

/-- A chain of renamed factors can subsequently be normalized. All
source and target gates are actual covered clauses in one ambient DB. -/
theorem replace_then_normalize {db : Formula} {p : Bool} {u v K : Nat}
    {xs ys : List Nat} {states : List (List Nat)}
    (left : BlockRows db p u xs)
    (pairs : FactorPairs (fun x y => EqProof db x y K) xs ys)
    (plan : MovePlan p ys states (normalizeFactors p ys))
    (count : states.length≤ys.length^2+ys.length)
    (inc : ∀ c∈constraints v (planGates p v (ys::states)),c∈db) :
    EqProof db (blockOutput u xs) (planLastOutput v ys states)
      (replaceCost K xs.length+normalizeCost xs.length+transCost) := by
  have right : BlockRows db p v ys := block_rows (fun c hc =>
    inc c (by rw [plan_constraints_cons]; exact List.mem_append_left _ hc))
  have first := block_replace_proof left right pairs
  have second := eq_proof_weaken (move_plan_proof plan (Nat.le_refl _) inc)
    (Nat.mul_le_mul_left (blockMoveCost ys.length+transCost) count)
  change EqProof db _ _ (normalizeCost ys.length) at second
  rw [← factor_pairs_length pairs] at second
  exact eq_proof_trans first second

def PinProof (db : Formula) (w : Nat) (b : Bool) (K : Nat) : Prop :=
  ∃ ss out,run db ss=some out ∧ ss.length≤K ∧ WirePin out w b

theorem eq_proof_pin {db : Formula} {u v K : Nat} {b : Bool}
    (eq : EqProof db u v K) (pin : WirePin db v b) :
    PinProof db u b (K+localSteps 3 2) := by
  obtain ⟨ps,next,ok,len,rel⟩ := eq
  obtain ⟨qs,out,check,bound,res⟩ := compose_pin (eq_symm rel) (pin.extend (run_subset ok))
  refine ⟨ps++qs,out,?_,?_,res⟩
  · rw [run_append,ok]
    exact check
  · rw [List.length_append]
    omega

/-- If the representative word cancels entirely, the original XOR
chain receives an actual zero unit consequence. -/
theorem replacement_cancels {db : Formula} {u v K : Nat}
    {xs ys : List Nat} {states : List (List Nat)}
    (left : BlockRows db true u xs)
    (pairs : FactorPairs (fun x y => EqProof db x y K) xs ys)
    (plan : MovePlan true ys states (normalizeFactors true ys))
    (count : states.length≤ys.length^2+ys.length)
    (zero : normalizeFactors true ys=[])
    (inc : ∀ c∈constraints v (planGates true v (ys::states)),c∈db) :
    PinProof db (blockOutput u xs) false
      (replaceCost K xs.length+normalizeCost xs.length+transCost+localSteps 3 2) := by
  have eq := replace_then_normalize left pairs plan count inc
  rw [plan_last_output plan,zero] at eq
  have rows := final_block_rows plan inc
  rw [zero] at rows
  exact eq_proof_pin eq rows.1

end PvsNP.CNF.ResolutionProof
