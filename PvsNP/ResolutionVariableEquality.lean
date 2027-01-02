import PvsNP.ResolutionRowReductionZero

/-! A variable multiplication equality without a zero premise on
the original polynomial row. This is the nonzero transport needed
for constructing clause-input polynomials from literal products. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open BooleanPolynomial.Calculus (reduce fits_reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def distEqualityCost (r : Nat) : Nat :=
  localSteps 5 3+2*localSteps 2 2+distributionCost*r

def distributedProduct (fresh a : Nat) (xs : List Nat) : Nat :=
  productEnd fresh (distSteps (fresh+2) a xs)

theorem dist_chain_equality {db : Formula} {x a z c : Nat} {ss : List DistStep}
    (rows : DistRows db x a z c ss)
    (init : WirePin db a false) (neutral : WirePin db c false) :
    EqProof db (chainEnd c (distributedChain ss)) (productEnd z ss) (distEqualityCost ss.length) := by
  obtain ⟨ps,d1,k1,l1,p1⟩ := compose_and_zero (dist_first_product rows) init
  have inc1 := run_subset k1
  obtain ⟨qs,d2,k2,l2,e2⟩ := compose_equal_pins (neutral.extend inc1) p1
  have inc2 := run_subset k2
  have r2 := dist_rows_extend (dist_rows_extend rows inc1) inc2
  obtain ⟨rs,out,k3,l3,e3⟩ := dist_chain_proof r2 e2
  refine ⟨ps++qs++rs,out,?_,?_,e3⟩
  · simp only [run_append,k1,Option.bind_some,k2,k3]
  · simp only [List.length_append]
    unfold distEqualityCost
    omega

theorem dist_equality_cost_mono {r s : Nat} (h : r≤s) :
    distEqualityCost r≤distEqualityCost s := by
  have m := Nat.mul_le_mul_left distributionCost h
  unfold distEqualityCost
  omega

theorem allocated_distribution_equality {db : Formula} {fresh x a : Nat} {xs : List Nat}
    (old : BlockRows db true a xs)
    (hx : x<fresh) (ha : blockOutput a xs<fresh) (fit : ∀ b∈xs,b<fresh) :
    WellFormed fresh (distGates fresh x a xs) ∧
    (distGates fresh x a xs).length=2+3*xs.length ∧
    GateRows (db++constraints fresh (distGates fresh x a xs)) (distributedProduct fresh a xs)
      (andGate (blockOutput a xs) x) ∧
    EqProof (db++constraints fresh (distGates fresh x a xs))
      (distributedOutput fresh a xs) (distributedProduct fresh a xs) (distEqualityCost xs.length) := by
  let ext := db++constraints fresh (distGates fresh x a xs)
  have inc : ∀ c∈db,c∈ext := fun c hc => List.mem_append_left _ hc
  have actual := dist_allocated_rows (chain_rows_extend old.2 inc)
    (fun c hc => List.mem_append_right db hc)
  have p := dist_chain_equality actual.2 (old.1.extend inc) actual.1
  have gate := dist_last_product actual.2
  refine ⟨dist_gates_wf hx ha fit,dist_gates_length _ _ _ _,?_,?_⟩
  · simpa only [distributedProduct,dist_old_chain,named_chain_end,blockOutput] using gate
  · simpa only [distributedOutput,distributedProduct,dist_steps_length] using p

def rawVarEqualityCost (n r : Nat) : Nat :=
  replaceCost (variableFactorCost n) r+distEqualityCost r+transCost

/-- Equality of the actual raw variable product with its direct AND. All added
definitions are fresh and ordered, and the returned row is fully
aligned to the actual polynomial's odd coefficient terms. -/
theorem allocated_raw_variable_equality {db : Formula} {n i fresh : Nat} {p : Poly} {a : RowWires}
    (le : n≤fresh) (lt : i<n) (fit : BooleanPolynomial.Fits n p)
    (old : a.Covered db n p) (earlier : a.Earlier fresh) :
    ∃ extra : List PvsNP.CircuitCNF.Gate,
      let gs := variableRawBase n fresh i a p++extra
      WellFormed fresh gs ∧ gs.length≤rawVarGateCost n p.length ∧
      (variableRawResult n fresh i a p).Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤rawVarEqualityCost n p.length ∧
        (variableRawResult n fresh i a p).Covered out n (rawVarProduct n i p) ∧
        GateRows out (distributedProduct fresh a.start (monomialOutputs a.plans)) (andGate a.output i) ∧
        WireEq out (variableRawResult n fresh i a p).output (distributedProduct fresh a.start (monomialOutputs a.plans)) := by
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
  obtain ⟨dw,dl,product,eq⟩ := allocated_distribution_equality old.2.2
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
  have products := dist_allocated_factor_pairs (chain_rows_extend old.2.2.2 oldInc) distInc
  have supports := aligned_appended_supports lt fit old.1 target.1
  have nextLe : n≤next := by unfold next; omega
  obtain ⟨extra,ew,el,pairs⟩ := allocate_product_matches nextLe lt
    (old.extend oldInc).2.1 target.2.1 (aligned_factors_fit old.1 fit) supports products
  let full := mid++constraints next extra
  have midInc : ∀ c∈mid,c∈full := fun c hc => List.mem_append_left _ hc
  have allOld : ∀ c∈db,c∈full := fun c hc => midInc c (oldInc c hc)
  have allDist : ∀ c∈constraints fresh dist,c∈full := fun c hc => midInc c (distInc c hc)
  have distEq : EqProof full (distributedOutput fresh a.start xs)
      (distributedProduct fresh a.start xs) (distEqualityCost xs.length) := by
    apply eq_proof_embed eq
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact allOld c h
    · exact allDist c h
  have prod : GateRows full (distributedProduct fresh a.start xs) (andGate a.output i) := by
    apply product.extend
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact allOld c h
    · exact allDist c h
  have compare := distributed_block_compare (chain_rows_extend old.2.2.2 allOld)
    allDist (block_rows_extend target.2.2 midInc) pairs
  have combined := eq_proof_trans (eq_proof_symm compare) distEq
  obtain ⟨ss,out,ok,sl,relation⟩ := combined
  have targetFinal := target.extend (fun c hc => run_subset ok c (midInc c hc))
  have vl : n≤v := by unfold v variableRawStart; omega
  have bw : WellFormed fresh base :=
    BooleanPolynomial.Calculus.Closure.wf_append dw (row_gates_wf vl rawFit)
  have count := aligned_length old.1
  have xcount : xs.length≤p.length := by simpa only [xs,monomial_outputs_length] using count
  have endRow : result.Earlier next := by
    have h := allocated_row_earlier v raw
    change result.Earlier (v+(rowGates v raw).length) at h
    have eq : next=v+(rowGates v raw).length := by
      unfold next base variableRawBase v variableRawStart
      rw [List.length_append,Nat.add_assoc]
    rwa [eq]
  refine ⟨extra,BooleanPolynomial.Calculus.Closure.wf_append bw ew,?_,?_,ss,out,?_,?_,⟨targetFinal,prod.extend (run_subset ok),relation⟩⟩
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
  · have d := dist_equality_cost_mono xcount
    have r := replace_cost_mono (K := variableFactorCost n) xcount
    change ss.length≤replaceCost (variableFactorCost n) xs.length+distEqualityCost xs.length+transCost at sl
    unfold rawVarEqualityCost
    omega

theorem allocated_reduce_equality {db : Formula} {n fresh : Nat} {p : Poly} {a : RowWires}
    (le : n≤fresh) (fit : BooleanPolynomial.Fits n p)
    (old : a.Covered db n p) (earlier : a.Earlier fresh) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed fresh gs ∧
      gs.length≤reduceRowGateCost n p.length (reduce p).length ∧
      (allocatedRow fresh (reduce p)).Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤polynomialCompareCost n p.length (reduce p).length ∧
        (allocatedRow fresh (reduce p)).Covered out n (reduce p) ∧
        WireEq out a.output (allocatedRow fresh (reduce p)).output := by
  let r := reduce p
  let result := allocatedRow fresh r
  let base := rowGates fresh r
  let next := fresh+base.length
  let mid := db++constraints fresh base
  let ms := a.plans++result.plans
  have oldInc : ∀ c∈db,c∈mid := fun c hc => List.mem_append_left _ hc
  have rowInc : ∀ c∈constraints fresh base,c∈mid := fun c hc => List.mem_append_right _ hc
  have old' := old.extend oldInc
  have resultFit : BooleanPolynomial.Fits n r := fits_reduce fit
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
  obtain ⟨extra,ew,el,eq⟩ := allocated_reduce_comparison (start := next) valid
    (fun m hm => List.mem_append_left result.plans hm)
    (fun m hm => List.mem_append_right a.plans hm) refs old'.2.2 target.2.2 old'.1 target.1
  let full := mid++constraints next extra
  have midInc : ∀ c∈mid,c∈full := fun c hc => List.mem_append_left _ hc
  obtain ⟨ss,out,ok,count,relation⟩ := eq
  have targetFinal := target.extend (fun c hc => run_subset ok c (midInc c hc))
  refine ⟨base++extra,BooleanPolynomial.Calculus.Closure.wf_append (row_gates_wf le resultFit) ew,
    ?_,?_,ss,out,?_,count,⟨targetFinal,relation⟩⟩
  · have g := row_gates_length (start := fresh) resultFit
    change base.length≤(n+2)*(reduce p).length+1 at g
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

theorem dist_product_before_sum {start a c z : Nat} {xs : List Nat}
    (hz : z<c) (hc : c+1=start) :
    productEnd z (distSteps start a xs)<
      chainEnd c (distributedChain (distSteps start a xs)) := by
  induction xs generalizing start a c z with
  | nil => exact hz
  | cons x xs ih =>
    change productEnd (start+1) (distSteps (start+3) (a+1) xs)<
      chainEnd (start+2) (distributedChain (distSteps (start+3) (a+1) xs))
    exact ih (by omega) (by omega)

theorem distributed_product_earlier (fresh a : Nat) (xs : List Nat) :
    distributedProduct fresh a xs<distributedOutput fresh a xs :=
  dist_product_before_sum (by omega) (by omega)

def variableEqualityGateCost (n r s : Nat) : Nat :=
  rawVarGateCost n r+reduceRowGateCost n r s

def variableEqualityProofCost (n r s : Nat) : Nat :=
  rawVarEqualityCost n r+polynomialCompareCost n r s+transCost

/-- Allocate the actual reduced variable product and a direct AND
of the original output and input variable, with an independently
checked numbered equality. The old row need not be zero. -/
theorem allocated_variable_equality {db : Formula} {n i fresh : Nat} {p : Poly} {a : RowWires}
    (le : n≤fresh) (lt : i<n) (fit : BooleanPolynomial.Fits n p)
    (old : a.Covered db n p) (earlier : a.Earlier fresh) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires, ∃ v : Nat,
      WellFormed fresh gs ∧ gs.length≤variableEqualityGateCost n p.length (reduce (rawVarProduct n i p)).length ∧
      w.Earlier (fresh+gs.length) ∧ v<fresh+gs.length ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤variableEqualityProofCost n p.length (reduce (rawVarProduct n i p)).length ∧
        w.Covered out n (reduce (rawVarProduct n i p)) ∧
        GateRows out v (andGate a.output i) ∧ WireEq out w.output v := by
  obtain ⟨extra,wf,len,past,ps,mid,ok,pl,cov,prod,eq⟩ :=
    allocated_raw_variable_equality le lt fit old earlier
  let gs := variableRawBase n fresh i a p++extra
  let v := distributedProduct fresh a.start (monomialOutputs a.plans)
  let raw := rawVarProduct n i p
  let r := reduce raw
  let w := allocatedRow (fresh+gs.length) r
  have next : n≤fresh+gs.length := by omega
  obtain ⟨hs,hw,hl,wp,qs,out,done,ql,wc,rel⟩ :=
    allocated_reduce_equality next (raw_var_fits (i := i) fit) cov past
  obtain ⟨ts,combined,checked,tl,inc⟩ := join_gate_runs ok done
  have oldInc : ∀ c∈mid,c∈combined := fun c hc =>
    inc c (run_subset done c (List.mem_append_left _ hc))
  obtain ⟨us,final,finished,ul,e⟩ := compose_trans
    (eq_symm (rel.extend inc)) (eq.extend oldInc)
  have ninc := run_subset finished
  refine ⟨gs++hs,w,v,BooleanPolynomial.Calculus.Closure.wf_append wf hw,?_,?_,?_,
    ts++us,final,?_,?_,(wc.extend inc).extend ninc,(prod.extend oldInc).extend ninc,e⟩
  · have rl : raw.length=p.length := raw_var_length _ _ _
    change gs.length≤rawVarGateCost n p.length at len
    change hs.length≤reduceRowGateCost n raw.length r.length at hl
    rw [rl] at hl
    rw [List.length_append]
    change gs.length+hs.length≤rawVarGateCost n p.length+reduceRowGateCost n p.length r.length
    omega
  · simpa only [List.length_append,Nat.add_assoc] using wp
  · have pv := distributed_product_earlier fresh a.start (monomialOutputs a.plans)
    have last := distributed_output_last fresh i a.start (monomialOutputs a.plans)
    change v<distributedOutput fresh a.start (monomialOutputs a.plans) at pv
    change _+1=fresh+(variableDistGates fresh i a).length at last
    unfold gs variableRawBase
    simp only [List.length_append]
    omega
  · rw [run_append,checked]
    exact finished
  · have rl : raw.length=p.length := raw_var_length _ _ _
    change qs.length≤polynomialCompareCost n raw.length r.length at ql
    rw [rl] at ql
    rw [List.length_append,tl]
    change us.length≤transCost at ul
    change ps.length+qs.length+us.length≤rawVarEqualityCost n p.length+polynomialCompareCost n p.length r.length+transCost
    omega

end PvsNP.CNF.ResolutionProof
