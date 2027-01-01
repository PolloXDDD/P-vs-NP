import PvsNP.ResolutionFactorRewrites

/-! Materialize the combinatorial trace as a list of intermediate
factor words. This accounts for the fresh gate budget needed to
represent all intermediate chains; the global proof transport
through these allocated blocks is proved in ResolutionNormalizationProof. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (WellFormed constraints)

def MovePlan (p : Bool) (start : List Nat) : List (List Nat) → List Nat → Prop
  | [],out => out=start
  | next::rest,out => FactorMove p start next ∧ MovePlan p next rest out

theorem factor_move_length {p : Bool} {xs ys : List Nat} (h : FactorMove p xs ys) :
    ys.length≤xs.length := by
  cases h <;> simp <;> omega

theorem factor_move_subset {p : Bool} {xs ys : List Nat} (h : FactorMove p xs ys) :
    ∀ a∈ys,a∈xs := by
  cases h with
  | exchange pre post x y =>
    intro a ha
    simp at ha ⊢
    rcases ha with h|h|h|h <;> simp [h]
  | cancel pre post x h =>
    intro a ha
    simp at ha ⊢
    rcases ha with h|h <;> simp [h]
  | duplicate pre post x h =>
    intro a ha
    simpa using ha

theorem plan_of_trace {p : Bool} {k : Nat} {xs ys : List Nat} (h : FactorTrace p k xs ys) :
    ∃ states,MovePlan p xs states ys ∧ states.length=k ∧
      (∀ st∈states,st.length≤xs.length ∧ ∀ a∈st,a∈xs) := by
  induction h with
  | refl xs => exact ⟨[],rfl,rfl,by simp⟩
  | @step n xs ys zs move rest ih =>
    obtain ⟨states,plan,len,fit⟩ := ih
    refine ⟨ys::states,⟨move,plan⟩,by simp [len],?_⟩
    intro st hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨factor_move_length move,factor_move_subset move⟩
    · obtain ⟨sl,sm⟩ := fit st hm
      exact ⟨Nat.le_trans sl (factor_move_length move),fun a ha => factor_move_subset move a (sm a ha)⟩

theorem normalization_plan (p : Bool) (xs : List Nat) :
    ∃ states,MovePlan p xs states (normalizeFactors p xs) ∧
      states.length≤xs.length^2+xs.length ∧
      (∀ st∈states,st.length≤xs.length ∧ ∀ a∈st,a∈xs) := by
  obtain ⟨k,bound,trace⟩ := normalize_factor_trace p xs
  obtain ⟨states,plan,len,fit⟩ := plan_of_trace trace
  exact ⟨states,plan,len ▸ bound,fit⟩

def neutral (parity : Bool) : Bool := !parity

def factorBlock (p : Bool) (start : Nat) (xs : List Nat) : List PvsNP.CircuitCNF.Gate :=
  .constant (neutral p)::chainGates (factorOp p) start xs

def blockSize (xs : List Nat) : Nat := 1+xs.length

def blockOutput (start : Nat) (xs : List Nat) : Nat := start+xs.length

def planGates (p : Bool) (start : Nat) : List (List Nat)→List PvsNP.CircuitCNF.Gate
  | [] => []
  | xs::rest => factorBlock p start xs++planGates p (start+blockSize xs) rest

theorem factor_block_length (p : Bool) (start : Nat) (xs : List Nat) :
    (factorBlock p start xs).length=blockSize xs := by
  simp [factorBlock,blockSize,chain_gates_length,Nat.add_comm]

theorem factor_block_wf {p : Bool} {start : Nat} {xs : List Nat}
    (fit : ∀ a∈xs,a<start) : WellFormed start (factorBlock p start xs) := by
  exact ⟨trivial,chain_gates_wf (fun a ha => Nat.lt_trans (fit a ha) (by omega))⟩

theorem plan_gates_wf {p : Bool} {start : Nat} {states : List (List Nat)}
    (fit : ∀ xs∈states,∀ a∈xs,a<start) : WellFormed start (planGates p start states) := by
  induction states generalizing start with
  | nil => trivial
  | cons xs rest ih =>
    apply BooleanPolynomial.Calculus.Closure.wf_append (factor_block_wf (fit xs (by simp)))
    rw [factor_block_length]
    apply ih
    intro ys hy a ha
    have h := fit ys (by simp [hy]) a ha
    omega

theorem plan_gates_length {p : Bool} {start L : Nat} {states : List (List Nat)}
    (fit : ∀ xs∈states,xs.length≤L) :
    (planGates p start states).length≤(1+L)*states.length := by
  induction states generalizing start with
  | nil => simp [planGates]
  | cons xs rest ih =>
    have h := fit xs (by simp)
    have tail := ih (start := start+blockSize xs) (fun ys hy => fit ys (by simp [hy]))
    rw [planGates,List.length_append,factor_block_length,List.length_cons,Nat.mul_succ]
    unfold blockSize at tail ⊢
    omega

/-- Allocate a genuine fresh block for the original word and every
intermediate normalized word. At most cubic gate growth in the
original factor word length; actual numbered equality proofs of
the complete trace are composed in the subsequent proof module. -/
theorem allocated_normalization_plan {p : Bool} {start : Nat} {xs : List Nat}
    (fit : ∀ a∈xs,a<start) :
    ∃ states,MovePlan p xs states (normalizeFactors p xs) ∧
      states.length≤xs.length^2+xs.length ∧
      WellFormed start (planGates p start (xs::states)) ∧
      (planGates p start (xs::states)).length≤(1+xs.length)*(xs.length^2+xs.length+1) := by
  obtain ⟨states,plan,bound,inc⟩ := normalization_plan p xs
  have bd : ∀ ys∈xs::states,ys.length≤xs.length := by
    intro ys h
    rcases List.mem_cons.mp h with rfl|hm
    · exact Nat.le_refl _
    · exact (inc ys hm).1
  have wf : ∀ ys∈xs::states,∀ a∈ys,a<start := by
    intro ys h a ha
    rcases List.mem_cons.mp h with rfl|hm
    · exact fit a ha
    · exact fit a ((inc ys hm).2 a ha)
  refine ⟨states,plan,bound,plan_gates_wf wf,Nat.le_trans (plan_gates_length bd) ?_⟩
  exact Nat.mul_le_mul_left _ (by simp; omega)

end PvsNP.CNF.ResolutionProof
