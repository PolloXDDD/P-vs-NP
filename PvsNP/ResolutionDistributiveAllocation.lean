import PvsNP.ResolutionDistributiveChain

/-! Actual fresh gate allocation for the distributive chain.
Two initial definitions and three per original factor suffice.
All original accumulator and factor wires are earlier coordinates. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints WellFormed)

def distSteps (start a : Nat) : List Nat→List DistStep
  | [] => []
  | b::bs =>
    ⟨b,a+1,start,start+1,start+2⟩::distSteps (start+3) (a+1) bs

def distBodyGates (start x a c : Nat) : List Nat→List PvsNP.CircuitCNF.Gate
  | [] => []
  | b::bs => [andGate b x,andGate (a+1) x,xorGate c start]++
    distBodyGates (start+3) x (a+1) (start+2) bs

def distGates (fresh x a : Nat) (xs : List Nat) : List PvsNP.CircuitCNF.Gate :=
  [andGate a x,.constant false]++distBodyGates (fresh+2) x a (fresh+1) xs

def distributedOutput (fresh a : Nat) (xs : List Nat) : Nat :=
  chainEnd (fresh+1) (distributedChain (distSteps (fresh+2) a xs))

def distributedFactors (fresh a : Nat) (xs : List Nat) : List Nat :=
  (distSteps (fresh+2) a xs).map DistStep.productFactor

theorem dist_steps_length (start a : Nat) (xs : List Nat) :
    (distSteps start a xs).length=xs.length := by
  induction xs generalizing start a with
  | nil => rfl
  | cons b bs ih => simp [distSteps,ih]

theorem dist_old_chain (start a : Nat) (xs : List Nat) :
    oldChain (distSteps start a xs)=namedChain a xs := by
  induction xs generalizing start a with
  | nil => rfl
  | cons b bs ih =>
    change (b,a+1)::oldChain (distSteps (start+3) (a+1) bs)=
      (b,a+1)::namedChain (a+1) bs
    rw [ih]

theorem dist_body_length (start x a c : Nat) (xs : List Nat) :
    (distBodyGates start x a c xs).length=3*xs.length := by
  induction xs generalizing start a c with
  | nil => rfl
  | cons b bs ih =>
    change ([andGate b x,andGate (a+1) x,xorGate c start]++
      distBodyGates (start+3) x (a+1) (start+2) bs).length=3*(b::bs).length
    rw [List.length_append,ih]
    simp; omega

theorem dist_gates_length (fresh x a : Nat) (xs : List Nat) :
    (distGates fresh x a xs).length=2+3*xs.length := by
  rw [distGates,List.length_append,dist_body_length]
  rfl

theorem dist_body_wf {start x a c : Nat} {xs : List Nat}
    (hx : x<start) (ha : a+xs.length<start) (hc : c<start)
    (fit : ∀ b∈xs,b<start) : WellFormed start (distBodyGates start x a c xs) := by
  induction xs generalizing start a c with
  | nil => trivial
  | cons b bs ih =>
    have hb := fit b (by simp)
    have ha' : a+1<start+1 := by simp only [List.length_cons] at ha; omega
    refine ⟨⟨hb,hx⟩,⟨⟨ha',by omega⟩,⟨⟨by omega,by omega⟩,?_⟩⟩⟩
    apply ih (start := start+3) (a := a+1) (c := start+2)
    · omega
    · simp only [List.length_cons] at ha
      omega
    · omega
    · intro b hb
      have h := fit b (by simp [hb])
      omega

theorem dist_gates_wf {fresh x a : Nat} {xs : List Nat}
    (hx : x<fresh) (ha : a+xs.length<fresh) (fit : ∀ b∈xs,b<fresh) :
    WellFormed fresh (distGates fresh x a xs) := by
  refine ⟨⟨by omega,hx⟩,trivial,?_⟩
  apply dist_body_wf (start := fresh+2) (x := x) (a := a) (c := fresh+1)
  · omega
  · omega
  · omega
  · intro b hb
    have h := fit b hb
    omega

theorem dist_body_rows {db : Formula} {start x a z c : Nat} {xs : List Nat}
    (old : ChainRows db Bool.xor a (namedChain a xs))
    (pre : GateRows db z (andGate a x))
    (inc : ∀ f∈constraints start (distBodyGates start x a c xs),f∈db) :
    DistRows db x a z c (distSteps start a xs) := by
  induction xs generalizing start a z c with
  | nil => exact pre
  | cons b bs ih =>
    have term : GateRows db start (andGate b x) :=
      actual_gate_rows (j := 0) (gs := distBodyGates start x a c (b::bs)) rfl inc
    have prod : GateRows db (start+1) (andGate (a+1) x) :=
      actual_gate_rows (j := 1) (gs := distBodyGates start x a c (b::bs)) rfl inc
    have sum : GateRows db (start+2) (xorGate c start) :=
      actual_gate_rows (j := 2) (gs := distBodyGates start x a c (b::bs)) rfl inc
    refine ⟨pre,old.1,term,sum,ih old.2 prod ?_⟩
    intro f hf
    apply inc
    rw [distBodyGates,ExtendedResolution.constraints_append]
    exact List.mem_append_right _ hf

theorem dist_allocated_rows {db : Formula} {fresh x a : Nat} {xs : List Nat}
    (old : ChainRows db Bool.xor a (namedChain a xs))
    (inc : ∀ f∈constraints fresh (distGates fresh x a xs),f∈db) :
    WirePin db (fresh+1) false ∧
      DistRows db x a fresh (fresh+1) (distSteps (fresh+2) a xs) := by
  have prod : GateRows db fresh (andGate a x) :=
    actual_gate_rows (j := 0) (gs := distGates fresh x a xs) rfl inc
  have zero : GateRows db (fresh+1) (.constant false) :=
    actual_gate_rows (j := 1) (gs := distGates fresh x a xs) rfl inc
  refine ⟨constant_pin zero,dist_body_rows old prod ?_⟩
  intro f hf
  apply inc
  rw [distGates,ExtendedResolution.constraints_append]
  exact List.mem_append_right _ hf

theorem dist_body_sum_end {start a c : Nat} {xs : List Nat} (h : c+1=start) :
    chainEnd c (distributedChain (distSteps start a xs))+1=start+3*xs.length := by
  induction xs generalizing start a c with
  | nil => simpa [distSteps,distributedChain,chainEnd] using h
  | cons b bs ih =>
    have e := ih (start := start+3) (a := a+1) (c := start+2) (by omega)
    change chainEnd (start+2) (distributedChain (distSteps (start+3) (a+1) bs))+1=_
    rw [e,List.length_cons,Nat.mul_succ]
    omega

theorem distributed_output_last (fresh x a : Nat) (xs : List Nat) :
    distributedOutput fresh a xs+1=fresh+(distGates fresh x a xs).length := by
  unfold distributedOutput
  rw [dist_body_sum_end (by omega),dist_gates_length]
  omega

theorem distributed_factors_length (fresh a : Nat) (xs : List Nat) :
    (distributedFactors fresh a xs).length=xs.length := by
  simp [distributedFactors,dist_steps_length]

theorem dist_factor_bounds {start a b : Nat} {xs : List Nat}
    (h : b∈(distSteps start a xs).map DistStep.productFactor) :
    start≤b ∧ b<start+3*xs.length := by
  induction xs generalizing start a with
  | nil => simp [distSteps] at h
  | cons t ts ih =>
    change b∈start::(distSteps (start+3) (a+1) ts).map DistStep.productFactor at h
    rcases List.mem_cons.mp h with rfl|h
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · obtain ⟨lo,hi⟩ := ih h
      rw [List.length_cons,Nat.mul_succ]
      omega

theorem distributed_factor_earlier {fresh x a b : Nat} {xs : List Nat}
    (h : b∈distributedFactors fresh a xs) :
    b<fresh+(distGates fresh x a xs).length := by
  have hi := (dist_factor_bounds h).2
  rw [dist_gates_length]
  omega

theorem dist_zero_cost_mono {a b : Nat} (h : a≤b) : distZeroCost a≤distZeroCost b := by
  have l := Nat.mul_le_mul_left distributionCost h
  unfold distZeroCost
  omega

/-- Entire distributed product chain: actual fresh ordered
definitions, exact gate count, last-output identity, and a checked
numbered zero proof deriving the distributed sum from the old zero
row. The original factor wires may be repeated or aliased. -/
theorem allocated_distribution_zero {db : Formula} {fresh x a : Nat} {xs : List Nat}
    (old : BlockRows db true a xs) (zero : WirePin db (blockOutput a xs) false)
    (hx : x<fresh) (ha : blockOutput a xs<fresh) (fit : ∀ b∈xs,b<fresh) :
    WellFormed fresh (distGates fresh x a xs) ∧
    (distGates fresh x a xs).length=2+3*xs.length ∧
    distributedOutput fresh a xs+1=fresh+(distGates fresh x a xs).length ∧
    PinProof (db++constraints fresh (distGates fresh x a xs))
      (distributedOutput fresh a xs) false (distZeroCost xs.length) := by
  let ext := db++constraints fresh (distGates fresh x a xs)
  have inc : ∀ c∈db,c∈ext := fun c hc => List.mem_append_left _ hc
  have actual := dist_allocated_rows (chain_rows_extend old.2 inc)
    (fun c hc => List.mem_append_right db hc)
  have p := dist_chain_zero actual.2 (old.1.extend inc) actual.1
    (by simpa only [dist_old_chain,named_chain_end,blockOutput] using zero.extend inc)
  exact ⟨dist_gates_wf hx ha fit,dist_gates_length _ _ _ _,distributed_output_last _ _ _ _,
    by simpa only [distributedOutput,dist_steps_length] using p⟩

end PvsNP.CNF.ResolutionProof
