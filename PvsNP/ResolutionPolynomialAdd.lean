import PvsNP.ResolutionPolynomialRows

/-! Simulate the actual addition inference of the explicit
polynomial calculus by extending the gate circuit and deriving a
new zero unit in ordinary numbered resolution. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open BooleanPolynomial.Calculus (reduce fits_reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def addRawGates (start : Nat) (a b : RowWires) : List PvsNP.CircuitCNF.Gate :=
  factorBlock true start (monomialOutputs (a.plans++b.plans))

def addReducedStart (start : Nat) (a b : RowWires) : Nat :=
  start+(addRawGates start a b).length

def sumTargetResult (start : Nat) (a b : RowWires) (r : Poly) : RowWires :=
  allocatedRow (addReducedStart start a b) r

def sumTargetBase (start : Nat) (a b : RowWires) (r : Poly) : List PvsNP.CircuitCNF.Gate :=
  addRawGates start a b++rowGates (addReducedStart start a b) r

def addResult (start : Nat) (a b : RowWires) (p q : Poly) : RowWires :=
  sumTargetResult start a b (reduce (p++q))

def addBase (start : Nat) (a b : RowWires) (p q : Poly) : List PvsNP.CircuitCNF.Gate :=
  sumTargetBase start a b (reduce (p++q))

def addGateCost (n r s : Nat) : Nat :=
  r+1+(n+2)*s+1+wordGateBound r+wordGateBound s

def addProofCost (n r s : Nat) : Nat :=
  concatZeroCost r+polynomialCompareCost n r s+localSteps 3 2

theorem add_gate_cost_mono {n a b c d : Nat} (ha : a≤c) (hb : b≤d) :
    addGateCost n a b≤addGateCost n c d := by
  have x := word_gate_bound_mono ha
  have y := word_gate_bound_mono hb
  have z := Nat.mul_le_mul_left (n+2) hb
  unfold addGateCost
  omega

theorem add_proof_cost_mono {n a b c d : Nat} (ha : a≤c) (hb : b≤d) :
    addProofCost n a b≤addProofCost n c d := by
  have x := concat_zero_cost_mono ha
  have y := polynomial_compare_cost_mono (L := n) ha hb
  unfold addProofCost
  omega

theorem fits_append {n : Nat} {p q : Poly}
    (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q) :
    BooleanPolynomial.Fits n (p++q) := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact hp t h
  · exact hq t h

theorem add_raw_length (start : Nat) (a b : RowWires) :
    (addRawGates start a b).length=1+(a.plans.length+b.plans.length) := by
  rw [addRawGates,factor_block_length,blockSize,monomial_outputs_length,List.length_append]

theorem add_raw_wf {start : Nat} {a b : RowWires}
    (ea : a.Earlier start) (eb : b.Earlier start) :
    WellFormed start (addRawGates start a b) := by
  apply factor_block_wf
  intro i hi
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hi
  rcases List.mem_append.mp hm with h|h
  · exact ea.2 m h
  · exact eb.2 m h

/-- All new gates are conservative fresh definitions. The checked
resolution run derives the chosen explicit target row's zero unit
from previously covered operand zero units, not by adding a unit
to the extension formula. The returned row interface and all old
rows remain usable by a later inference. The target must have the
same normalized coefficient word for every representative key. -/
theorem allocated_sum_target {db : Formula} {n start : Nat} {p q r : Poly} {a b : RowWires}
    (le : n≤start) (rp : BooleanPolynomial.Fits n r)
    (same : ∀ key : Bits→Nat,normalizeFactors true (polynomialWord key r)=
      normalizeFactors true (polynomialWord key (p++q)))
    (ap : a.Proved db n p) (bp : b.Proved db n q)
    (ea : a.Earlier start) (eb : b.Earlier start) :
    ∃ extra : List PvsNP.CircuitCNF.Gate,
      let gs := sumTargetBase start a b r++extra
      WellFormed start gs ∧
      gs.length≤addGateCost n (p.length+q.length) r.length ∧
      (sumTargetResult start a b r).Earlier (start+gs.length) ∧
      ∃ ss out,run (db++constraints start gs) ss=some out ∧
        ss.length≤addProofCost n (p.length+q.length) r.length ∧
        (sumTargetResult start a b r).Proved out n r := by
  let raw := addRawGates start a b
  let v := addReducedStart start a b
  let result := sumTargetResult start a b r
  let base := sumTargetBase start a b r
  let fresh := start+base.length
  let mid := db++constraints start base
  let xs := a.plans++b.plans
  let ms := xs++result.plans
  have old : ∀ c∈db,c∈mid := fun c hc => List.mem_append_left _ hc
  have rawInc : ∀ c∈constraints start raw,c∈mid := by
    intro c hc
    apply List.mem_append_right
    change c∈constraints start (raw++rowGates v r)
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_left _ hc
  have rowInc : ∀ c∈constraints v (rowGates v r),c∈mid := by
    intro c hc
    apply List.mem_append_right
    change c∈constraints start (raw++rowGates v r)
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_right _ hc
  have covered : result.Covered mid n r := allocated_row_covered rp rowInc
  have va : ∀ m∈a.plans,m.Valid mid n := (ap.extend old).1.2.1
  have vb : ∀ m∈b.plans,m.Valid mid n := (bp.extend old).1.2.1
  have valid : ∀ m∈ms,m.Valid mid n := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · rcases List.mem_append.mp h with g|g
      · exact va m g
      · exact vb m g
    · exact covered.2.1 m h
  have nextRow : result.Earlier fresh := by
    have h := allocated_row_earlier v r
    change result.Earlier (v+(rowGates v r).length) at h
    have eq : fresh=v+(rowGates v r).length := by
      unfold fresh base sumTargetBase v addReducedStart
      rw [List.length_append,Nat.add_assoc]
    rwa [eq]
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
  have zero := xor_concat_zero left.1.2.2 right.1.2.2 joined left.2 right.2
  have lcount := aligned_length ap.1.1
  have rcount := aligned_length bp.1.1
  have rawZero : PinProof mid (blockOutput start (monomialOutputs xs)) false
      (concatZeroCost (p.length+q.length)) := by
    rw [monomial_outputs_length,monomial_outputs_length] at zero
    exact pin_proof_weaken (by simpa only [xs,monomial_outputs_append] using zero)
      (concat_zero_cost_mono (by omega))
  obtain ⟨extra,ew,elen,eq⟩ := allocated_aligned_comparison (start := fresh) valid
    (fun m hm => List.mem_append_left result.plans hm) (fun m hm => List.mem_append_right xs hm)
    past rawRows covered.2.2 (aligned_append ap.1.1 bp.1.1) covered.1 same
  let full := mid++constraints fresh extra
  have midInc : ∀ c∈mid,c∈full := fun c hc => List.mem_append_left _ hc
  have comb := pin_proof_transport (pin_proof_embed rawZero midInc) (eq_proof_symm eq)
  obtain ⟨ss,out,check,count,pin⟩ := comb
  have resultCovered := covered.extend (fun c hc => run_subset check c (midInc c hc))
  have vw : n≤v := by unfold v addReducedStart; omega
  have bw : WellFormed start base :=
    BooleanPolynomial.Calculus.Closure.wf_append (add_raw_wf ea eb) (row_gates_wf vw rp)
  refine ⟨extra,BooleanPolynomial.Calculus.Closure.wf_append bw ew,?_,?_,ss,out,?_,?_,⟨resultCovered,pin⟩⟩
  · have ng := row_gates_length (start := v) rp
    have rg := add_raw_length start a b
    change (base++extra).length≤_
    rw [List.length_append]
    change (raw++rowGates v r).length+extra.length≤_
    rw [List.length_append]
    change raw.length=_ at rg
    unfold addGateCost
    simp only [List.length_append] at elen
    change extra.length≤wordGateBound (p.length+q.length)+wordGateBound r.length at elen
    change _≤(p.length+q.length)+1+(n+2)*r.length+1+wordGateBound (p.length+q.length)+wordGateBound r.length
    omega
  · apply nextRow.mono
    change start+base.length≤start+(base++extra).length
    rw [List.length_append]
    omega
  · change run (db++constraints start (base++extra)) ss=some out
    rw [ExtendedResolution.constraints_append,← List.append_assoc]
    exact check
  · unfold addProofCost
    simp only [List.length_append] at count
    exact count


/-- Actual addition is the particular target selected by reduce. -/
theorem allocated_polynomial_add {db : Formula} {n start : Nat} {p q : Poly} {a b : RowWires}
    (le : n≤start) (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q)
    (ap : a.Proved db n p) (bp : b.Proved db n q)
    (ea : a.Earlier start) (eb : b.Earlier start) :
    ∃ extra : List PvsNP.CircuitCNF.Gate,
      let gs := addBase start a b p q++extra
      WellFormed start gs ∧
      gs.length≤addGateCost n (p.length+q.length) (reduce (p++q)).length ∧
      (addResult start a b p q).Earlier (start+gs.length) ∧
      ∃ ss out,run (db++constraints start gs) ss=some out ∧
        ss.length≤addProofCost n (p.length+q.length) (reduce (p++q)).length ∧
        (addResult start a b p q).Proved out n (reduce (p++q)) := by
  exact allocated_sum_target le (fits_reduce (fits_append hp hq))
    (fun key => polynomial_word_reduce key (p++q)) ap bp ea eb

end PvsNP.CNF.ResolutionProof
