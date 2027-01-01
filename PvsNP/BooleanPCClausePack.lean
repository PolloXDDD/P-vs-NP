import PvsNP.BooleanPCResolutionNamed

/-! Allocate any finite list of independently named clause circuits
in one fresh ordered extension. The allocation is explicit and
its gate count is linear in literal occurrences and clause count. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints)

structure ClauseBlock where
  start : Nat
  clause : Clause
  deriving DecidableEq,Repr

def ClauseBlock.wire (b : ClauseBlock) : Nat := clauseWire b.start b.clause

def allocateClauses (start : Nat) : Formula → List ClauseBlock
  | [] => []
  | c::cs => ⟨start,c⟩::allocateClauses (clauseWire start c+1) cs

def packedGates (start : Nat) : Formula → List Gate
  | [] => []
  | c::cs => clauseGates start c++packedGates (clauseWire start c+1) cs

theorem allocated_clauses (start : Nat) (f : Formula) :
    (allocateClauses start f).map ClauseBlock.clause=f := by
  induction f generalizing start with
  | nil => rfl
  | cons c cs ih => simp [allocateClauses,ih]

theorem clause_block_end (start : Nat) (c : Clause) :
    start+(clauseGates start c).length=clauseWire start c+1 := by
  rw [clause_gates_length,clauseWire]
  omega

theorem packed_gates_length (start : Nat) (f : Formula) :
    (packedGates start f).length=f.length+2*literalCount f := by
  induction f generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp only [packedGates,List.length_append,clause_gates_length,ih,literalCount,
      List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem wf_append {n : Nat} {gs hs : List Gate}
    (wf : WellFormed n gs) (h : WellFormed (n+gs.length) hs) :
    WellFormed n (gs++hs) := by
  induction gs generalizing n with
  | nil => simpa using h
  | cons g gs ih =>
    refine ⟨wf.1,ih wf.2 ?_⟩
    have e : n+1+gs.length=n+(g::gs).length := by simp; omega
    rwa [e]

theorem packed_wf {start : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded start f) : WellFormed start (packedGates start f) := by
  induction f generalizing start with
  | nil => trivial
  | cons c cs ih =>
    apply wf_append (clause_gates_wf (bd c (by simp)))
    rw [clause_block_end]
    apply ih
    intro e he l hl
    have lt := bd e (by simp [he]) l hl
    unfold clauseWire
    omega

theorem allocated_block_bounds {start : Nat} {f : Formula} {b : ClauseBlock}
    (hb : b∈allocateClauses start f) :
    start≤b.start ∧ b.wire<start+(packedGates start f).length := by
  induction f generalizing start with
  | nil => simp [allocateClauses] at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with eq|mem
    · subst b
      change start≤start ∧ clauseWire start c<start+(clauseGates start c++packedGates (clauseWire start c+1) cs).length
      rw [List.length_append,←Nat.add_assoc,clause_block_end]
      omega
    · obtain ⟨lo,hi⟩ := ih mem
      change start≤b.start ∧ b.wire<start+(clauseGates start c++packedGates (clauseWire start c+1) cs).length
      rw [List.length_append,←Nat.add_assoc,clause_block_end]
      have h : start≤clauseWire start c+1 := by unfold clauseWire; omega
      exact ⟨Nat.le_trans h lo,hi⟩

theorem allocated_gate_subset {m start : Nat} {f : Formula} {b : ClauseBlock}
    (hb : b∈allocateClauses start f) :
    ∀ p∈gateEquations m b.start (clauseGates b.start b.clause),
      p∈gateEquations m start (packedGates start f) := by
  induction f generalizing start with
  | nil => simp [allocateClauses] at hb
  | cons c cs ih =>
    intro p hp
    rw [packedGates,gate_equations_append,clause_block_end]
    rcases List.mem_cons.mp hb with eq|mem
    · subst b
      exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (ih mem p hp)

theorem allocated_clause_derived {m start : Nat} {f : Formula} {b : ClauseBlock}
    {inputs : List Poly} (hb : b∈allocateClauses start f)
    (h : ∀ p∈gateEquations m start (packedGates start f),Derivable m 3 inputs p) :
    ClauseDerived m inputs b.start b.clause :=
  fun p hp => h p (allocated_gate_subset hb p hp)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
