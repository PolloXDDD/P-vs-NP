import PvsNP.ResolutionPolynomialRegistry

/-! Allocate the actual gates of an explicit polynomial row.
The variable masks become already normalized AND words; no caller
has to supply a monomial plan or a semantic relation. The row output
is a fresh XOR accumulator of the allocated monomial wires. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly Fits)
open BooleanPolynomial.Calculus (reduce fits_reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def maskPlan (start : Nat) (s : Bits) : MonomialPlan := ⟨start,maskFactors 0 s,[]⟩

def maskPlans (start : Nat) : List Bits→List MonomialPlan
  | [] => []
  | s::ss => maskPlan start s::maskPlans (start+blockSize (maskFactors 0 s)) ss

def maskGates (start : Nat) : List Bits→List PvsNP.CircuitCNF.Gate
  | [] => []
  | s::ss => factorBlock false start (maskFactors 0 s)++
    maskGates (start+blockSize (maskFactors 0 s)) ss

theorem mask_plan_support (start : Nat) (s : Bits) :
    (maskPlan start s).support=maskFactors 0 s := mask_factors_fixed 0 s

theorem mask_plans_support (start : Nat) (ss : List Bits) :
    (maskPlans start ss).map MonomialPlan.support=ss.map (maskFactors 0) := by
  induction ss generalizing start with
  | nil => rfl
  | cons s ss ih => simp [maskPlans,mask_plan_support,ih]

theorem mask_plans_length (start : Nat) (ss : List Bits) :
    (maskPlans start ss).length=ss.length := by
  induction ss generalizing start with
  | nil => rfl
  | cons s ss ih => simp [maskPlans,ih]

theorem mask_gates_split (start : Nat) (s : Bits) (ss : List Bits) :
    constraints start (maskGates start (s::ss)) =
      constraints start (factorBlock false start (maskFactors 0 s))++
      constraints (start+blockSize (maskFactors 0 s)) (maskGates (start+blockSize (maskFactors 0 s)) ss) := by
  rw [maskGates,ExtendedResolution.constraints_append,factor_block_length]

theorem mask_gates_length {start n : Nat} {ss : List Bits}
    (fit : ∀ s∈ss,s.length=n) : (maskGates start ss).length≤(1+n)*ss.length := by
  induction ss generalizing start with
  | nil => simp [maskGates]
  | cons s ss ih =>
    have h := mask_factors_length 0 s
    rw [fit s (by simp)] at h
    have tail := ih (start := start+blockSize (maskFactors 0 s)) (fun x hx => fit x (by simp [hx]))
    rw [maskGates,List.length_append,factor_block_length,List.length_cons,Nat.mul_succ]
    unfold blockSize at *
    omega

theorem mask_gates_wf {start n : Nat} {ss : List Bits}
    (le : n≤start) (fit : ∀ s∈ss,s.length=n) : WellFormed start (maskGates start ss) := by
  induction ss generalizing start with
  | nil => trivial
  | cons s ss ih =>
    have wf : WellFormed start (factorBlock false start (maskFactors 0 s)) := by
      apply factor_block_wf
      intro a ha
      have h := (mask_factors_bounds ha).2
      rw [fit s (by simp)] at h
      omega
    apply BooleanPolynomial.Calculus.Closure.wf_append wf
    rw [factor_block_length]
    exact ih (by omega) (fun x hx => fit x (by simp [hx]))

theorem mask_plans_output_bound {start : Nat} {ss : List Bits} {m : MonomialPlan}
    (h : m∈maskPlans start ss) : m.output<start+(maskGates start ss).length := by
  induction ss generalizing start with
  | nil => simp [maskPlans] at h
  | cons s ss ih =>
    rcases List.mem_cons.mp h with rfl|h
    · rw [maskGates,List.length_append,factor_block_length]
      unfold MonomialPlan.output maskPlan blockOutput blockSize
      simp only
      omega
    · have b := ih h
      rw [maskGates,List.length_append,factor_block_length]
      omega

theorem mask_plans_valid {db : Formula} {start n : Nat} {ss : List Bits}
    (fit : ∀ s∈ss,s.length=n)
    (inc : ∀ c∈constraints start (maskGates start ss),c∈db) :
    ∀ m∈maskPlans start ss,m.Valid db n := by
  induction ss generalizing start with
  | nil => simp [maskPlans]
  | cons s ss ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl|h
    · have len := mask_factors_length 0 s
      rw [fit s (by simp)] at len
      refine ⟨len,mask_plan_support start s,by simp [maskPlan],?_⟩
      intro c hc
      apply inc
      rw [mask_gates_split]
      apply List.mem_append_left
      simpa [MonomialPlan.gates,maskPlan,planGates] using hc
    · apply ih (fun x hx => fit x (by simp [hx])) _ m h
      intro c hc
      exact inc c (by rw [mask_gates_split]; exact List.mem_append_right _ hc)

def rowMasks (p : Poly) : List Bits := (oddTerms p).map Prod.fst

def rowPlans (start : Nat) (p : Poly) : List MonomialPlan := maskPlans start (rowMasks p)

def rowSumStart (start : Nat) (p : Poly) : Nat := start+(maskGates start (rowMasks p)).length

def rowGates (start : Nat) (p : Poly) : List PvsNP.CircuitCNF.Gate :=
  maskGates start (rowMasks p)++factorBlock true (rowSumStart start p) (monomialOutputs (rowPlans start p))

def rowOutput (start : Nat) (p : Poly) : Nat :=
  blockOutput (rowSumStart start p) (monomialOutputs (rowPlans start p))

theorem row_alignment (start : Nat) (p : Poly) : RowAlignment p (rowPlans start p) := by
  unfold RowAlignment rowPlans rowMasks
  rw [mask_plans_support,List.map_map]
  rfl

theorem row_mask_fit {n : Nat} {p : Poly} (h : BooleanPolynomial.Fits n p) :
    ∀ s∈rowMasks p,s.length=n := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  exact h t (List.mem_filter.mp ht).1

theorem row_plans_length (start : Nat) (p : Poly) :
    (rowPlans start p).length=(oddTerms p).length := by
  simp [rowPlans,rowMasks,mask_plans_length]

theorem row_gates_length {n start : Nat} {p : Poly} (fit : BooleanPolynomial.Fits n p) :
    (rowGates start p).length≤(n+2)*p.length+1 := by
  have h := mask_gates_length (start := start) (row_mask_fit fit)
  have l : (oddTerms p).length≤p.length := List.length_filter_le _ _
  rw [rowGates,List.length_append,factor_block_length]
  simp only [blockSize,monomialOutputs,List.length_map,row_plans_length] 
  have ml : (rowMasks p).length=(oddTerms p).length := by simp [rowMasks]
  rw [ml] at h
  have b := Nat.mul_le_mul_left (1+n) l
  rw [show n+2=(1+n)+1 by omega,Nat.add_mul,Nat.one_mul]
  omega

theorem row_output_last (start : Nat) (p : Poly) :
    rowOutput start p+1=start+(rowGates start p).length := by
  unfold rowOutput blockOutput rowSumStart rowGates
  rw [List.length_append,factor_block_length]
  unfold blockSize
  omega

theorem row_gates_wf {n start : Nat} {p : Poly} (le : n≤start) (fit : BooleanPolynomial.Fits n p) :
    WellFormed start (rowGates start p) := by
  apply BooleanPolynomial.Calculus.Closure.wf_append (mask_gates_wf le (row_mask_fit fit))
  apply factor_block_wf
  intro a ha
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ha
  exact mask_plans_output_bound hm

theorem row_plans_valid {db : Formula} {n start : Nat} {p : Poly}
    (fit : BooleanPolynomial.Fits n p) (inc : ∀ c∈constraints start (rowGates start p),c∈db) :
    ∀ m∈rowPlans start p,m.Valid db n := by
  apply mask_plans_valid (row_mask_fit fit)
  intro c hc
  apply inc
  rw [rowGates,ExtendedResolution.constraints_append]
  exact List.mem_append_left _ hc

theorem row_sum_rows {db : Formula} {start : Nat} {p : Poly}
    (inc : ∀ c∈constraints start (rowGates start p),c∈db) :
    BlockRows db true (rowSumStart start p) (monomialOutputs (rowPlans start p)) := by
  apply block_rows
  intro c hc
  apply inc
  rw [rowGates,ExtendedResolution.constraints_append]
  exact List.mem_append_right _ hc

theorem row_plan_output_before_end {start : Nat} {p : Poly} {m : MonomialPlan}
    (hm : m∈rowPlans start p) : m.output<start+(rowGates start p).length := by
  have h := mask_plans_output_bound hm
  rw [rowGates,List.length_append]
  omega

end PvsNP.CNF.ResolutionProof
