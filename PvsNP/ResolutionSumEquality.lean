import PvsNP.ResolutionVariableEquality

/-! Equality of a joined XOR accumulator and the actual XOR of two
independently named rows. Neither operand need be zero. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints gateFormula WellFormed)
open BooleanPolynomial (Poly)
open BooleanPolynomial.Calculus (reduce fits_reduce)

def sumIdentityPremises : Formula :=
  constraints 2 [xorGate 0 1]++[wireUnit 1 false]

theorem sum_identity_bounded : BooleanPolynomial.Bounded 3 sumIdentityPremises := by
  intro c hc l hl
  simp [sumIdentityPremises,constraints,xorGate,gateFormula,wireUnit] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl|rfl <;> decide

theorem sum_identity_entails (a : Nat→Bool)
    (h : Residual.satisfies a sumIdentityPremises) : a 0=a 2 := by
  obtain ⟨g,u⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have e := (wire_unit_model a 1 false).mp (u _ (by simp))
  have z := (PvsNP.CircuitCNF.gate_correct a 2 (xorGate 0 1)).mp (by simpa [constraints] using g)
  simpa [xorGate,PvsNP.CircuitCNF.Gate.eval,e] using z.symm

def sumIdentityCost : Nat := 2*localSteps 5 3

theorem compose_sum_identity {db : Formula} {a b z : Nat}
    (g : GateRows db z (xorGate a b)) (pin : WirePin db b false) :
    EqProof db a z sumIdentityCost := by
  let r := localMap [a,b,z]
  have cov : LiveCovered (rename r sumIdentityPremises) db := by
    change LiveCovered (gateFormula z (xorGate a b)++[wireUnit b false]) db
    exact live_append.mpr ⟨g,pin_live pin⟩
  exact live_alias_equality sum_identity_bounded (by decide : sumIdentityPremises.length≤5) cov sum_identity_entails

def sumGadgetGates : List PvsNP.CircuitCNF.Gate :=
  [xorGate 1 2,xorGate 0 1,xorGate 0 4,xorGate 3 2]

def sumPremises : Formula := constraints 4 sumGadgetGates++wireEqual 3 5

theorem sum_bounded : BooleanPolynomial.Bounded 8 sumPremises := by
  intro c hc l hl
  simp [sumPremises,sumGadgetGates,constraints,xorGate,gateFormula,wireEqual,wireClause] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl|rfl <;> decide

theorem sum_entails (a : Nat→Bool) (h : Residual.satisfies a sumPremises) : a 7=a 6 := by
  obtain ⟨g,e⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have eq := (wire_equal_model a 3 5).mp e
  have fixed := PvsNP.CircuitCNF.model_run 4 a sumGadgetGates g
  have fifth := congrFun fixed 5
  simp [sumGadgetGates,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,
    xorGate,PvsNP.CircuitCNF.Gate.eval] at fifth
  have same : PvsNP.CircuitCNF.run 4 a sumGadgetGates 7=
      PvsNP.CircuitCNF.run 4 a sumGadgetGates 6 := by
    simp [sumGadgetGates,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,xorGate,PvsNP.CircuitCNF.Gate.eval]
    rw [eq,← fifth]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl
  rw [fixed] at same
  exact same

def sumStepCost : Nat := 2*localSteps 18 8

theorem compose_sum_step {db : Formula} {a b f c B Z Y C : Nat}
    (preEq : WireEq db c Z)
    (old : GateRows db B (xorGate b f))
    (pre : GateRows db Z (xorGate a b))
    (next : GateRows db Y (xorGate a B))
    (joined : GateRows db C (xorGate c f)) :
    EqProof db C Y sumStepCost := by
  let r := localMap [a,b,f,c,B,Z,Y,C]
  have cov : LiveCovered (rename r sumPremises) db := by
    change LiveCovered ((gateFormula B (xorGate b f)++
      (gateFormula Z (xorGate a b)++(gateFormula Y (xorGate a B)++
      gateFormula C (xorGate c f))))++wireEqual c Z) db
    exact live_append.mpr ⟨live_append.mpr ⟨old,live_append.mpr ⟨pre,live_append.mpr
      ⟨next,joined⟩⟩⟩,eq_live preEq⟩
  exact live_alias_equality sum_bounded (by decide : sumPremises.length≤18) cov sum_entails

/-- One fresh direct XOR for each existing right-prefix wire. -/
def sumPrefixGates (a b : Nat) : Nat→List PvsNP.CircuitCNF.Gate
  | 0 => [xorGate a b]
  | k+1 => xorGate a b::sumPrefixGates a (b+1) k

theorem sum_prefix_length (a b k : Nat) : (sumPrefixGates a b k).length=k+1 := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [sumPrefixGates,ih]

theorem sum_prefix_wf {start a b k : Nat}
    (ha : a<start) (hb : b+k<start) : WellFormed start (sumPrefixGates a b k) := by
  induction k generalizing start b with
  | zero => exact ⟨⟨ha,by omega⟩,trivial⟩
  | succ k ih =>
    exact ⟨⟨ha,by omega⟩,ih (by omega) (by omega)⟩

theorem sum_prefix_gate {db : Formula} {start a b k j : Nat}
    (hj : j≤k) (inc : ∀ c∈constraints start (sumPrefixGates a b k),c∈db) :
    GateRows db (start+j) (xorGate a (b+j)) := by
  induction k generalizing start b j with
  | zero =>
    have e : j=0 := by omega
    subst j
    exact actual_gate_rows (j := 0) (gs := sumPrefixGates a b 0) rfl inc
  | succ k ih =>
    cases j with
    | zero => exact actual_gate_rows (j := 0) (gs := sumPrefixGates a b (k+1)) rfl inc
    | succ j =>
      have g := ih (start := start+1) (b := b+1) (j := j) (by omega)
        (fun c hc => inc c (List.mem_append_right _ hc))
      simpa only [Nat.add_assoc,Nat.add_comm 1] using g

/-- Move through the actual named suffix, carrying an equality
between the joined output so far and its direct XOR counterpart. -/
theorem sum_suffix_equality {db : Formula} {a b c z : Nat} {xs : List Nat}
    (old : ChainRows db Bool.xor b (namedChain b xs))
    (joined : ChainRows db Bool.xor c (namedChain c xs))
    (gates : ∀ j≤xs.length,GateRows db (z+j) (xorGate a (b+j)))
    (initial : WireEq db c z) :
    EqProof db (c+xs.length) (z+xs.length) (sumStepCost*xs.length) := by
  induction xs generalizing db b c z with
  | nil => exact ⟨[],db,rfl,by simp,initial⟩
  | cons f fs ih =>
    have first : GateRows db z (xorGate a b) := gates 0 (by simp)
    have second : GateRows db (z+1) (xorGate a (b+1)) := gates 1 (by simp)
    obtain ⟨ps,next,ok,len,eq⟩ := compose_sum_step initial old.1 first second joined.1
    have inc := run_subset ok
    have shifted : ∀ j≤fs.length,GateRows next (z+1+j) (xorGate a (b+1+j)) := by
      intro j hj
      have q := (gates (1+j) (by simp; omega)).extend inc
      simpa only [Nat.add_assoc] using q
    obtain ⟨qs,out,done,bound,last⟩ := ih (chain_rows_extend old.2 inc)
      (chain_rows_extend joined.2 inc) shifted eq
    refine ⟨ps++qs,out,?_,?_,?_⟩
    · rw [run_append,ok]
      exact done
    · simp only [List.length_append,List.length_cons,Nat.mul_succ]
      omega
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using last

def concatEqualityCost (k l : Nat) : Nat :=
  2*localSteps 2 2+binaryRuleCost*k+sumIdentityCost+transCost+sumStepCost*l

theorem concat_equality_cost_mono {k l r s : Nat} (hk : k≤r) (hl : l≤s) :
    concatEqualityCost k l≤concatEqualityCost r s := by
  have h := Nat.mul_le_mul_left binaryRuleCost hk
  have g := Nat.mul_le_mul_left sumStepCost hl
  unfold concatEqualityCost
  omega

theorem xor_concat_equality {db : Formula} {u v w z : Nat} {xs ys : List Nat}
    (left : BlockRows db true u xs) (right : BlockRows db true v ys)
    (joined : BlockRows db true w (xs++ys))
    (gates : ∀ j≤ys.length,GateRows db (z+j) (xorGate (blockOutput u xs) (v+j))) :
    EqProof db (blockOutput w (xs++ys)) (z+ys.length) (concatEqualityCost xs.length ys.length) := by
  obtain ⟨pre,tail⟩ := named_rows_split joined.2
  have prefixRows : BlockRows db true w xs := ⟨joined.1,pre⟩
  have p := block_congruence_proof prefixRows left
  have g : GateRows db z (xorGate (blockOutput u xs) v) := gates 0 (by simp)
  have q := compose_sum_identity g right.1
  obtain ⟨ps,next,ok,len,eq⟩ := eq_proof_trans p q
  have inc := run_subset ok
  obtain ⟨qs,out,check,bound,res⟩ := sum_suffix_equality (a := blockOutput u xs)
    (chain_rows_extend right.2 inc) (chain_rows_extend tail inc)
    (fun j hj => (gates j hj).extend inc) eq
  refine ⟨ps++qs,out,?_,?_,?_⟩
  · rw [run_append,ok]
    exact check
  · simp only [List.length_append]
    unfold concatEqualityCost
    omega
  · simpa only [blockOutput,List.length_append,Nat.add_assoc] using res

def sumEqualityBase (start : Nat) (a b : RowWires) (r : Poly) : List PvsNP.CircuitCNF.Gate :=
  sumTargetBase start a b r++sumPrefixGates a.output b.start b.plans.length

def sumDirectWire (start : Nat) (a b : RowWires) (r : Poly) : Nat :=
  start+(sumTargetBase start a b r).length+b.plans.length

def sumEqualityGateCost (n k l s : Nat) : Nat := addGateCost n (k+l) s+l+1

def sumEqualityProofCost (n k l s : Nat) : Nat :=
  concatEqualityCost k l+polynomialCompareCost n (k+l) s+transCost

/-- The target's coefficient-word identity is explicitly supplied.
No arbitrary semantic equivalence or zero premise is used. -/
theorem allocated_sum_equality {db : Formula} {n start : Nat} {p q r : Poly} {a b : RowWires}
    (le : n≤start) (rp : BooleanPolynomial.Fits n r)
    (same : ∀ key : Bits→Nat,normalizeFactors true (polynomialWord key r)=
      normalizeFactors true (polynomialWord key (p++q)))
    (ap : a.Covered db n p) (bp : b.Covered db n q)
    (ea : a.Earlier start) (eb : b.Earlier start) :
    ∃ extra : List PvsNP.CircuitCNF.Gate,
      let gs := sumEqualityBase start a b r++extra
      WellFormed start gs ∧
      gs.length≤sumEqualityGateCost n p.length q.length r.length ∧
      (sumTargetResult start a b r).Earlier (start+gs.length) ∧
      sumDirectWire start a b r<start+gs.length ∧
      ∃ ss out,run (db++constraints start gs) ss=some out ∧
        ss.length≤sumEqualityProofCost n p.length q.length r.length ∧
        (sumTargetResult start a b r).Covered out n r ∧
        GateRows out (sumDirectWire start a b r) (xorGate a.output b.output) ∧
        WireEq out (sumTargetResult start a b r).output (sumDirectWire start a b r) := by
  let raw := addRawGates start a b
  let v := addReducedStart start a b
  let result := sumTargetResult start a b r
  let prebase := sumTargetBase start a b r
  let z := start+prebase.length
  let pg := sumPrefixGates a.output b.start b.plans.length
  let base := sumEqualityBase start a b r
  let fresh := start+base.length
  let mid := db++constraints start base
  let xs := a.plans++b.plans
  let ms := xs++result.plans
  have old : ∀ c∈db,c∈mid := fun c hc => List.mem_append_left _ hc
  have preInc : ∀ c∈constraints start prebase,c∈mid := by
    intro c hc
    apply List.mem_append_right
    change c∈constraints start (prebase++pg)
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_left _ hc
  have rawInc : ∀ c∈constraints start raw,c∈mid := by
    intro c hc
    apply preInc
    change c∈constraints start (raw++rowGates v r)
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_left _ hc
  have rowInc : ∀ c∈constraints v (rowGates v r),c∈mid := by
    intro c hc
    apply preInc
    change c∈constraints start (raw++rowGates v r)
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_right _ hc
  have prefixInc : ∀ c∈constraints z pg,c∈mid := by
    intro c hc
    apply List.mem_append_right
    change c∈constraints start (prebase++pg)
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_right _ hc
  have covered : result.Covered mid n r := allocated_row_covered rp rowInc
  have va : ∀ m∈a.plans,m.Valid mid n := (ap.extend old).2.1
  have vb : ∀ m∈b.plans,m.Valid mid n := (bp.extend old).2.1
  have valid : ∀ m∈ms,m.Valid mid n := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · rcases List.mem_append.mp h with g|g
      · exact va m g
      · exact vb m g
    · exact covered.2.1 m h
  have nextRow : result.Earlier fresh := by
    have h := allocated_row_earlier v r
    apply h.mono
    unfold fresh base sumEqualityBase sumTargetBase v addReducedStart
    simp only [List.length_append]
    omega
  have past : ∀ m∈ms,m.output<fresh := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · rcases List.mem_append.mp h with g|g
      · exact Nat.lt_of_lt_of_le (ea.2 m g) (by unfold fresh; omega)
      · exact Nat.lt_of_lt_of_le (eb.2 m g) (by unfold fresh; omega)
    · exact nextRow.2 m h
  have rawRows : BlockRows mid true start (monomialOutputs xs) := block_rows rawInc
  have joined : BlockRows mid true start (monomialOutputs a.plans++monomialOutputs b.plans) := by
    simpa only [xs,monomial_outputs_append] using rawRows
  have left := ap.extend old
  have right := bp.extend old
  have pref : ∀ j≤(monomialOutputs b.plans).length,GateRows mid (z+j) (xorGate a.output (b.start+j)) := by
    intro j hj
    rw [monomial_outputs_length] at hj
    exact sum_prefix_gate hj prefixInc
  have direct : GateRows mid (sumDirectWire start a b r) (xorGate a.output b.output) := by
    have g := pref b.plans.length (by rw [monomial_outputs_length]; exact Nat.le_refl _)
    simpa only [sumDirectWire,z,RowWires.output,blockOutput,monomial_outputs_length] using g
  have concat := xor_concat_equality left.2.2 right.2.2 joined pref
  have lcount := aligned_length ap.1
  have rcount := aligned_length bp.1
  have rawEq : EqProof mid (blockOutput start (monomialOutputs xs)) (sumDirectWire start a b r)
      (concatEqualityCost p.length q.length) := by
    rw [monomial_outputs_length,monomial_outputs_length] at concat
    exact eq_proof_weaken (by simpa only [xs,monomial_outputs_append,sumDirectWire,z] using concat)
      (concat_equality_cost_mono lcount rcount)
  obtain ⟨extra,ew,elen,eq⟩ := allocated_aligned_comparison (start := fresh) valid
    (fun m hm => List.mem_append_left result.plans hm) (fun m hm => List.mem_append_right xs hm)
    past rawRows covered.2.2 (aligned_append ap.1 bp.1) covered.1 same
  let full := mid++constraints fresh extra
  have midInc : ∀ c∈mid,c∈full := fun c hc => List.mem_append_left _ hc
  have comb := eq_proof_trans (eq_proof_symm eq) (eq_proof_embed rawEq midInc)
  obtain ⟨ss,out,check,count,relation⟩ := comb
  have resultCovered := covered.extend (fun c hc => run_subset check c (midInc c hc))
  have vw : n≤v := by unfold v addReducedStart; omega
  have pw : WellFormed start prebase :=
    BooleanPolynomial.Calculus.Closure.wf_append (add_raw_wf ea eb) (row_gates_wf vw rp)
  have bpast : b.start+b.plans.length<start := by
    simpa only [RowWires.output,blockOutput,monomial_outputs_length] using eb.1
  have apast := ea.1
  have gw : WellFormed z pg := sum_prefix_wf (by unfold z; omega) (by unfold z; omega)
  have bw : WellFormed start base := BooleanPolynomial.Calculus.Closure.wf_append pw gw
  refine ⟨extra,BooleanPolynomial.Calculus.Closure.wf_append bw ew,?_,?_,?_,ss,out,?_,?_,
    resultCovered,(direct.extend midInc).extend (run_subset check),relation⟩
  · have ng := row_gates_length (start := v) rp
    have rg := add_raw_length start a b
    have pglen := sum_prefix_length a.output b.start b.plans.length
    change (base++extra).length≤_
    unfold base sumEqualityBase sumTargetBase
    simp only [List.length_append]
    change raw.length=_ at rg
    change pg.length=_ at pglen
    simp only [List.length_append] at elen
    change extra.length≤wordGateBound (p.length+q.length)+wordGateBound r.length at elen
    unfold sumEqualityGateCost addGateCost
    change raw.length+(rowGates v r).length+pg.length+extra.length≤_
    omega
  · apply nextRow.mono
    change start+base.length≤start+(base++extra).length
    rw [List.length_append]
    omega
  · have pglen : pg.length=b.plans.length+1 := sum_prefix_length _ _ _
    unfold sumDirectWire
    change z+b.plans.length<start+(base++extra).length
    unfold base sumEqualityBase
    change z+b.plans.length<start+(prebase++pg++extra).length
    simp only [List.length_append]
    unfold z
    omega
  · change run (db++constraints start (base++extra)) ss=some out
    rw [ExtendedResolution.constraints_append,← List.append_assoc]
    exact check
  · unfold sumEqualityProofCost
    simp only [List.length_append] at count
    omega

theorem allocated_add_equality {db : Formula} {n start : Nat} {p q : Poly} {a b : RowWires}
    (le : n≤start) (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q)
    (ap : a.Covered db n p) (bp : b.Covered db n q)
    (ea : a.Earlier start) (eb : b.Earlier start) :
    ∃ extra : List PvsNP.CircuitCNF.Gate,
      let r := reduce (p++q)
      let gs := sumEqualityBase start a b r++extra
      WellFormed start gs ∧
      gs.length≤sumEqualityGateCost n p.length q.length r.length ∧
      (sumTargetResult start a b r).Earlier (start+gs.length) ∧
      sumDirectWire start a b r<start+gs.length ∧
      ∃ ss out,run (db++constraints start gs) ss=some out ∧
        ss.length≤sumEqualityProofCost n p.length q.length r.length ∧
        (sumTargetResult start a b r).Covered out n r ∧
        GateRows out (sumDirectWire start a b r) (xorGate a.output b.output) ∧
        WireEq out (sumTargetResult start a b r).output (sumDirectWire start a b r) :=
  allocated_sum_equality le (fits_reduce (fits_append hp hq))
    (fun key => polynomial_word_reduce key (p++q)) ap bp ea eb

end PvsNP.CNF.ResolutionProof
