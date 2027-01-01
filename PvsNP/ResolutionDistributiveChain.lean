import PvsNP.ResolutionDistributiveRule

/-! Chain the local distributivity rule along arbitrary covered XOR
accumulators. A stored coordinate records actual gate indices, not
a proposed symbolic equality. Every consequence is a numbered run. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

structure DistStep where
  factor : Nat
  oldNext : Nat
  productFactor : Nat
  productNext : Nat
  sumNext : Nat
  deriving DecidableEq, Repr

def oldChain (steps : List DistStep) : Chain :=
  steps.map fun s => (s.factor,s.oldNext)

def distributedChain (steps : List DistStep) : Chain :=
  steps.map fun s => (s.productFactor,s.sumNext)

def productEnd (z : Nat) : List DistStep→Nat
  | [] => z
  | s::ss => productEnd s.productNext ss

def DistRows (db : Formula) (x a z c : Nat) : List DistStep→Prop
  | [] => GateRows db z (andGate a x)
  | s::ss => GateRows db z (andGate a x) ∧
      GateRows db s.oldNext (xorGate a s.factor) ∧
      GateRows db s.productFactor (andGate s.factor x) ∧
      GateRows db s.sumNext (xorGate c s.productFactor) ∧
      DistRows db x s.oldNext s.productNext s.sumNext ss

theorem dist_first_product {db : Formula} {x a z c : Nat} {ss : List DistStep}
    (h : DistRows db x a z c ss) : GateRows db z (andGate a x) := by
  cases ss with
  | nil => exact h
  | cons s ss => exact h.1

theorem dist_last_product {db : Formula} {x a z c : Nat} {ss : List DistStep}
    (h : DistRows db x a z c ss) :
    GateRows db (productEnd z ss) (andGate (chainEnd a (oldChain ss)) x) := by
  induction ss generalizing a z c with
  | nil => exact h
  | cons s ss ih => exact ih h.2.2.2.2

theorem dist_rows_extend {db out : Formula} {x a z c : Nat} {ss : List DistStep}
    (h : DistRows db x a z c ss) (inc : ∀ f∈db,f∈out) : DistRows out x a z c ss := by
  induction ss generalizing a z c with
  | nil => exact h.extend inc
  | cons s ss ih =>
    exact ⟨h.1.extend inc,h.2.1.extend inc,h.2.2.1.extend inc,
      h.2.2.2.1.extend inc,ih h.2.2.2.2⟩

theorem dist_old_rows {db : Formula} {x a z c : Nat} {ss : List DistStep}
    (h : DistRows db x a z c ss) : ChainRows db Bool.xor a (oldChain ss) := by
  induction ss generalizing a z c with
  | nil => trivial
  | cons s ss ih => exact ⟨h.2.1,ih h.2.2.2.2⟩

theorem dist_sum_rows {db : Formula} {x a z c : Nat} {ss : List DistStep}
    (h : DistRows db x a z c ss) : ChainRows db Bool.xor c (distributedChain ss) := by
  induction ss generalizing a z c with
  | nil => trivial
  | cons s ss ih => exact ⟨h.2.2.2.1,ih h.2.2.2.2⟩

/-- A local equality is advanced once per actual accumulator step.
The intermediate proofs are appended chronologically in one
database. No global equality is assumed. -/
theorem dist_chain_proof {db : Formula} {x a z c : Nat} {ss : List DistStep}
    (rows : DistRows db x a z c ss) (eq : WireEq db c z) :
    EqProof db (chainEnd c (distributedChain ss)) (productEnd z ss)
      (distributionCost*ss.length) := by
  induction ss generalizing db a z c with
  | nil => exact ⟨[],db,rfl,by simp,eq⟩
  | cons s ss ih =>
    have nextRows := rows.2.2.2.2
    obtain ⟨ps,next,ok,len,rel⟩ := compose_distribution eq rows.2.1 rows.1 rows.2.2.1
      (dist_first_product nextRows) rows.2.2.2.1
    obtain ⟨qs,out,check,bound,final⟩ := ih (dist_rows_extend nextRows (run_subset ok)) (eq_symm rel)
    refine ⟨ps++qs,out,?_,?_,final⟩
    · rw [run_append,ok]
      exact check
    · rw [List.length_append,List.length_cons,Nat.mul_succ]
      omega

def distZeroCost (n : Nat) : Nat :=
  2*localSteps 5 3+2*localSteps 2 2+distributionCost*n+localSteps 3 2

/-- Multiplication of a previously proved zero XOR row by an
arbitrary earlier wire gives a proved zero distributed sum. The
initial and final zero units are derived by actual AND transport;
all intermediate output equalities are genuinely numbered. -/
theorem dist_chain_zero {db : Formula} {x a z c : Nat} {ss : List DistStep}
    (rows : DistRows db x a z c ss)
    (init : WirePin db a false) (neutral : WirePin db c false)
    (last : WirePin db (chainEnd a (oldChain ss)) false) :
    PinProof db (chainEnd c (distributedChain ss)) false (distZeroCost ss.length) := by
  obtain ⟨ps,d1,k1,l1,p1⟩ := compose_and_zero (dist_first_product rows) init
  have inc1 := run_subset k1
  obtain ⟨qs,d2,k2,l2,e2⟩ := compose_equal_pins (neutral.extend inc1) p1
  have inc2 := run_subset k2
  have r2 := dist_rows_extend (dist_rows_extend rows inc1) inc2
  obtain ⟨rs,d3,k3,l3,e3⟩ := dist_chain_proof r2 e2
  have inc3 := run_subset k3
  have r3 := dist_rows_extend r2 inc3
  obtain ⟨ts,d4,k4,l4,p4⟩ := compose_and_zero (dist_last_product r3)
    (((last.extend inc1).extend inc2).extend inc3)
  obtain ⟨us,out,k5,l5,fin⟩ := compose_pin (eq_symm (e3.extend (run_subset k4))) p4
  refine ⟨ps++qs++rs++ts++us,out,?_,?_,fin⟩
  · rw [run_append,run_append,run_append,run_append,k1]
    simp [k2,k3,k4,k5]
  · simp only [List.length_append]
    unfold distZeroCost
    omega

end PvsNP.CNF.ResolutionProof
