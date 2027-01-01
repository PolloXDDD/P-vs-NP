import PvsNP.ResolutionDistributiveAllocation

/-! Retain the per-factor product gate identities and relate
noncontiguous distributed XOR chains to independently named chains.
A later monomial comparison can supply the factor equality proofs. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints)

def ProductPairs (db : Formula) (x : Nat) : List Nat→List Nat→Prop
  | [],[] => True
  | a::as,b::bs => GateRows db b (andGate a x) ∧ ProductPairs db x as bs
  | _,_ => False

theorem product_pairs_extend {db out : Formula} {x : Nat} {xs ys : List Nat}
    (h : ProductPairs db x xs ys) (inc : ∀ c∈db,c∈out) : ProductPairs out x xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons a as ih =>
    cases ys with
    | nil => exact h
    | cons b bs => exact ⟨h.1.extend inc,ih h.2⟩

theorem product_pairs_length {db : Formula} {x : Nat} {xs ys : List Nat}
    (h : ProductPairs db x xs ys) : xs.length=ys.length := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons b bs => exact False.elim h
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim h
    | cons b bs => simp [ih h.2]

theorem dist_factor_pairs {db : Formula} {x a z c : Nat} {ss : List DistStep}
    (h : DistRows db x a z c ss) :
    ProductPairs db x (ss.map DistStep.factor) (ss.map DistStep.productFactor) := by
  induction ss generalizing a z c with
  | nil => trivial
  | cons s ss ih => exact ⟨h.2.2.1,ih h.2.2.2.2⟩

theorem dist_steps_factors (start a : Nat) (xs : List Nat) :
    (distSteps start a xs).map DistStep.factor=xs := by
  induction xs generalizing start a with
  | nil => rfl
  | cons b bs ih => simp [distSteps,ih]

theorem dist_allocated_factor_pairs {db : Formula} {fresh x a : Nat} {xs : List Nat}
    (old : ChainRows db Bool.xor a (namedChain a xs))
    (inc : ∀ f∈constraints fresh (distGates fresh x a xs),f∈db) :
    ProductPairs db x xs (distributedFactors fresh a xs) := by
  have h := dist_factor_pairs (dist_allocated_rows old inc).2
  simpa only [dist_steps_factors,distributedFactors] using h

theorem distributed_chain_factors (fresh a : Nat) (xs : List Nat) :
    (distributedChain (distSteps (fresh+2) a xs)).map Prod.fst=distributedFactors fresh a xs := by
  simp [distributedChain,distributedFactors,List.map_map,Function.comp_def]

theorem chain_factors_from_pairs {db : Formula} {xs ys : Chain}
    (h : FactorPairs (WireEq db) (xs.map Prod.fst) (ys.map Prod.fst)) :
    ChainFactorsEq db xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons a as ih =>
    cases ys with
    | nil => exact h
    | cons b bs =>
      rcases a with ⟨a,z⟩
      rcases b with ⟨b,w⟩
      exact ⟨h.1,ih h.2⟩

/-- Generalize the earlier block replacement theorem to arbitrary
noncontiguous accumulator outputs. Every factor replacement has
a separate genuine numbered equality proof. -/
theorem chain_replace_proof {db : Formula} {op : Bool→Bool→Bool} {u v K : Nat}
    {xs ys : Chain} {b : Bool}
    (left : ChainRows db op u xs) (right : ChainRows db op v ys)
    (lp : WirePin db u b) (rp : WirePin db v b)
    (pairs : FactorPairs (fun a c => EqProof db a c K) (xs.map Prod.fst) (ys.map Prod.fst)) :
    EqProof db (chainEnd u xs) (chainEnd v ys) (replaceCost K xs.length) := by
  obtain ⟨ps,d1,k1,l1,rels⟩ := collect_factor_proofs pairs
  have inc1 := run_subset k1
  obtain ⟨qs,d2,k2,l2,eq⟩ := compose_equal_pins (lp.extend inc1) (rp.extend inc1)
  have inc2 := run_subset k2
  obtain ⟨rs,out,k3,l3,fin⟩ := chain_congruence
    (chain_rows_extend (chain_rows_extend left inc1) inc2)
    (chain_rows_extend (chain_rows_extend right inc1) inc2) eq
    (chain_factors_extend (chain_factors_from_pairs rels) inc2)
  refine ⟨ps++qs++rs,out,?_,?_,fin⟩
  · rw [run_append,run_append,k1]
    simp [k2,k3]
  · simp only [List.length_append,List.length_map] at *
    unfold replaceCost
    omega

theorem named_chain_factors (start : Nat) (xs : List Nat) :
    (namedChain start xs).map Prod.fst=xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons a as ih => simp [namedChain,ih]

/-- The allocated distributed XOR can be compared to an explicit
fresh standard block whose factors have been separately proved
equal to its product wires. This charges those equality proofs,
and uses no structural assumption about the actual output labels. -/
theorem distributed_block_compare {db : Formula} {fresh x a v K : Nat} {xs ys : List Nat}
    (old : ChainRows db Bool.xor a (namedChain a xs))
    (inc : ∀ f∈constraints fresh (distGates fresh x a xs),f∈db)
    (right : BlockRows db true v ys)
    (pairs : FactorPairs (fun b c => EqProof db b c K) (distributedFactors fresh a xs) ys) :
    EqProof db (distributedOutput fresh a xs) (blockOutput v ys) (replaceCost K xs.length) := by
  obtain ⟨zero,rows⟩ := dist_allocated_rows old inc
  have pair : FactorPairs (fun b c => EqProof db b c K)
      ((distributedChain (distSteps (fresh+2) a xs)).map Prod.fst) ((namedChain v ys).map Prod.fst) := by
    rw [distributed_chain_factors,named_chain_factors]
    exact pairs
  have proof := chain_replace_proof (dist_sum_rows rows) right.2 zero right.1 pair
  simpa only [distributedOutput,named_chain_end,blockOutput,distributedChain,List.length_map,dist_steps_length] using proof

end PvsNP.CNF.ResolutionProof
