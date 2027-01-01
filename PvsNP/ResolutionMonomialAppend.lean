import PvsNP.ResolutionDistributiveFactors

/-! Multiply an already named monomial by one variable, at the proof
level. Relate the explicit product gate to a named appended AND word,
and identify its canonical support with the real mask union. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (variableMask variable_mask_length)
open PvsNP.CircuitCNF (constraints)
open DecisionDiagram.Branching.CoverTable (union)

def appendFactorCost (n : Nat) : Nat :=
  2*localSteps 2 2+binaryRuleCost*n+binaryRuleCost

theorem append_factor_cost_mono {a b : Nat} (h : a≤b) :
    appendFactorCost a≤appendFactorCost b := by
  have e := Nat.mul_le_mul_left binaryRuleCost h
  unfold appendFactorCost
  omega

theorem appended_and_product {db : Formula} {u v w x : Nat} {xs : List Nat}
    (original : BlockRows db false u xs)
    (appended : BlockRows db false v (xs++[x]))
    (prod : GateRows db w (andGate (blockOutput u xs) x)) :
    EqProof db (blockOutput v (xs++[x])) w (appendFactorCost xs.length) := by
  obtain ⟨pre,tail⟩ := named_rows_split appended.2
  have prefixRows : BlockRows db false v xs := ⟨appended.1,pre⟩
  have gate : GateRows db (v+xs.length+1) (andGate (blockOutput v xs) x) := tail.1
  obtain ⟨ps,next,ok,len,eq⟩ := block_congruence_proof prefixRows original
  have inc := run_subset ok
  obtain ⟨qs,out,check,bound,fin⟩ := compose_binary (· && ·)
    (gate.extend inc) (prod.extend inc) eq (eq_refl next x)
  refine ⟨ps++qs,out,?_,?_,?_⟩
  · rw [run_append,ok]
    exact check
  · rw [List.length_append]
    unfold appendFactorCost
    omega
  · simpa only [blockOutput,List.length_append,List.length_cons,List.length_nil,
      Nat.zero_add,Nat.add_assoc] using fin

theorem mask_factors_false (start n : Nat) :
    maskFactors start (List.replicate n false)=[] := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,maskFactors,ih]

theorem mask_factors_variable {n i : Nat} (h : i<n) (start : Nat) :
    maskFactors start (variableMask n i)=[start+i] := by
  induction n generalizing i start with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [variableMask,maskFactors,mask_factors_false]
    | succ i =>
      have e := ih (i := i) (by omega) (start+1)
      simp only [variableMask,maskFactors,Bool.false_eq_true,ite_false]
      rw [e]
      congr 1
      omega

/-- This is the exact syntactic support of the appended word,
even if the old word itself has repetitions or is unsorted. -/
theorem appended_support_union {n i : Nat} {s : Bits} {xs : List Nat}
    (len : s.length=n) (lt : i<n)
    (support : normalizeFactors false xs=maskFactors 0 s) :
    normalizeFactors false (xs++[i])=maskFactors 0 (union s (variableMask n i)) := by
  apply strict_lists_eq (normalize_strict _ _) (mask_factors_strict _ _)
  intro a
  rw [normalize_and_mem,List.mem_append,mask_factors_union_mem (len.trans (variable_mask_length n i).symm)]
  rw [mask_factors_variable lt]
  simp only [Nat.zero_add]
  have same : a∈xs ↔ a∈maskFactors 0 s := by
    rw [← support,normalize_and_mem]
  rw [same]

/-- Once an actual appended monomial normalization is allocated,
its product wire can be compared with an independently allocated
monomial of the canonical union support. This retains all
numbered equality costs, including independently named constants. -/
theorem product_monomial_compare {db : Formula} {L : Nat} {u v : MonomialPlan}
    {w x : Nat}
    (original : u.Valid db L)
    (appended : v.Valid db L)
    (word : v.factors=u.factors++[x])
    (prod : GateRows db w (andGate u.output x))
    {target : MonomialPlan} (valid : target.Valid db L) (same : v.support=target.support) :
    EqProof db w target.output
      (appendFactorCost L+compareCost L L+transCost) := by
  have left : BlockRows db false u.start u.factors := by
    apply block_rows
    intro c hc
    apply original.2.2.2
    change c∈constraints u.start (planGates false u.start (u.factors::u.states))
    rw [plan_constraints_cons]
    exact List.mem_append_left _ hc
  have right : BlockRows db false v.start (u.factors++[x]) := by
    rw [← word]
    apply block_rows
    intro c hc
    apply appended.2.2.2
    change c∈constraints v.start (planGates false v.start (v.factors::v.states))
    rw [plan_constraints_cons]
    exact List.mem_append_left _ hc
  have e := appended_and_product left right prod
  rw [← word] at e
  have e' : EqProof db v.output w (appendFactorCost L) :=
    eq_proof_weaken e (append_factor_cost_mono original.1)
  exact eq_proof_trans (eq_proof_symm e') (MonomialPlan.compare appended valid same)

end PvsNP.CNF.ResolutionProof
