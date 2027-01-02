import PvsNP.ResolutionVariableFactorAllocation

/-! Fully allocate and derive the unreduced row obtained by multiplying
a previously proved polynomial by one variable. This is a proof
simulation: it does not search for a polynomial-calculus proof. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open PvsNP.CircuitCNF (constraints WellFormed)

def variableDistGates (fresh i : Nat) (a : RowWires) : List PvsNP.CircuitCNF.Gate :=
  distGates fresh i a.start (monomialOutputs a.plans)

def variableRawStart (fresh i : Nat) (a : RowWires) : Nat :=
  fresh+(variableDistGates fresh i a).length

def variableRawResult (n fresh i : Nat) (a : RowWires) (p : Poly) : RowWires :=
  allocatedRow (variableRawStart fresh i a) (rawVarProduct n i p)

def variableRawBase (n fresh i : Nat) (a : RowWires) (p : Poly) : List PvsNP.CircuitCNF.Gate :=
  variableDistGates fresh i a++rowGates (variableRawStart fresh i a) (rawVarProduct n i p)

def rawVarGateCost (n r : Nat) : Nat :=
  2+3*r+(n+2)*r+1+wordGateBound (n+1)*r

def rawVarProofCost (n r : Nat) : Nat :=
  distZeroCost r+replaceCost (variableFactorCost n) r+localSteps 3 2

/-- Inferred zero of the actual raw variable product. All added
definitions are fresh and ordered, and the returned row is fully
aligned to the actual polynomial's odd coefficient terms. -/
theorem allocated_raw_variable_product {db : Formula} {n i fresh : Nat} {p : Poly} {a : RowWires}
    (le : n≤fresh) (lt : i<n) (fit : BooleanPolynomial.Fits n p)
    (old : a.Proved db n p) (earlier : a.Earlier fresh) :
    ∃ extra : List PvsNP.CircuitCNF.Gate,
      let gs := variableRawBase n fresh i a p++extra
      WellFormed fresh gs ∧ gs.length≤rawVarGateCost n p.length ∧
      (variableRawResult n fresh i a p).Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤rawVarProofCost n p.length ∧
        (variableRawResult n fresh i a p).Proved out n (rawVarProduct n i p) := by
  let xs := monomialOutputs a.plans
  let dist := variableDistGates fresh i a
  let v := variableRawStart fresh i a
  let raw := rawVarProduct n i p
  let result := variableRawResult n fresh i a p
  let base := variableRawBase n fresh i a p
  let next := fresh+base.length
  let mid := db++constraints fresh base
  have xi : ∀ b∈xs,b<fresh := by
    intro b hb
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hb
    exact earlier.2 m hm
  obtain ⟨dw,dl,_,zero⟩ := allocated_distribution_zero old.1.2.2 old.2
    (by omega : i<fresh) earlier.1 xi
  have oldInc : ∀ c∈db,c∈mid := fun c hc => List.mem_append_left _ hc
  have distInc : ∀ c∈constraints fresh dist,c∈mid := by
    intro c hc
    apply List.mem_append_right
    change c∈constraints fresh (dist++rowGates v raw)
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_left _ hc
  have rowInc : ∀ c∈constraints v (rowGates v raw),c∈mid := by
    intro c hc
    apply List.mem_append_right
    change c∈constraints fresh (dist++rowGates v raw)
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_right _ hc
  have rawFit : BooleanPolynomial.Fits n raw := raw_var_fits fit
  have target : result.Covered mid n raw := allocated_row_covered rawFit rowInc
  have products := dist_allocated_factor_pairs (chain_rows_extend old.1.2.2.2 oldInc) distInc
  have supports := aligned_appended_supports lt fit old.1.1 target.1
  have nextLe : n≤next := by unfold next; omega
  obtain ⟨extra,ew,el,pairs⟩ := allocate_product_matches nextLe lt
    (old.extend oldInc).1.2.1 target.2.1 (aligned_factors_fit old.1.1 fit) supports products
  let full := mid++constraints next extra
  have midInc : ∀ c∈mid,c∈full := fun c hc => List.mem_append_left _ hc
  have allOld : ∀ c∈db,c∈full := fun c hc => midInc c (oldInc c hc)
  have allDist : ∀ c∈constraints fresh dist,c∈full := fun c hc => midInc c (distInc c hc)
  have zero' : PinProof full (distributedOutput fresh a.start xs) false (distZeroCost xs.length) := by
    apply pin_proof_embed zero
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact allOld c h
    · exact allDist c h
  have compare := distributed_block_compare (chain_rows_extend old.1.2.2.2 allOld)
    allDist (block_rows_extend target.2.2 midInc) pairs
  have combined := pin_proof_transport zero' (eq_proof_symm compare)
  obtain ⟨ss,out,ok,sl,pin⟩ := combined
  have targetFinal := target.extend (fun c hc => run_subset ok c (midInc c hc))
  have vl : n≤v := by unfold v variableRawStart; omega
  have bw : WellFormed fresh base :=
    BooleanPolynomial.Calculus.Closure.wf_append dw (row_gates_wf vl rawFit)
  have count := aligned_length old.1.1
  have xcount : xs.length≤p.length := by simpa only [xs,monomial_outputs_length] using count
  have endRow : result.Earlier next := by
    have h := allocated_row_earlier v raw
    change result.Earlier (v+(rowGates v raw).length) at h
    have eq : next=v+(rowGates v raw).length := by
      unfold next base variableRawBase v variableRawStart
      rw [List.length_append,Nat.add_assoc]
    rwa [eq]
  refine ⟨extra,BooleanPolynomial.Calculus.Closure.wf_append bw ew,?_,?_,ss,out,?_,?_,⟨targetFinal,pin⟩⟩
  · have rg := row_gates_length (start := v) rawFit
    have dl' : dist.length=2+3*xs.length := dl
    have rl : raw.length=p.length := raw_var_length n i p
    rw [rl] at rg
    have eb := Nat.mul_le_mul_left (wordGateBound (n+1)) count
    change (base++extra).length≤_
    rw [List.length_append]
    change (dist++rowGates v raw).length+extra.length≤_
    rw [List.length_append]
    unfold rawVarGateCost
    omega
  · apply endRow.mono
    change fresh+base.length≤fresh+(base++extra).length
    rw [List.length_append]
    omega
  · change run (db++constraints fresh (base++extra)) ss=some out
    rw [ExtendedResolution.constraints_append,← List.append_assoc]
    exact ok
  · have d := dist_zero_cost_mono xcount
    have r := replace_cost_mono (K := variableFactorCost n) xcount
    change ss.length≤distZeroCost xs.length+replaceCost (variableFactorCost n) xs.length+localSteps 3 2 at sl
    unfold rawVarProofCost
    omega

end PvsNP.CNF.ResolutionProof
