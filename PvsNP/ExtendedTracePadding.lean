import PvsNP.ExtendedProofEquivalence
import PvsNP.ResolutionTraceBounds

/-! Four literal clauses per conservative gate make the extension
layout rectangular. Repetition of actual clauses is the only
padding; this does not add new arbitrary premises. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Trace
open PvsNP.CircuitCNF (Gate gateFormula constraints WellFormed Model)
open ResolutionProof (Step run embed_run_exact)

def paddedGateFormula (i : Nat) (g : Gate) : Formula :=
  match g with
  | .constant b => List.replicate 4 [⟨i,b⟩]
  | .unary j f => gateFormula i (.unary j f)++gateFormula i (.unary j f)
  | .binary j k f => gateFormula i (.binary j k f)

theorem padded_gate_length (i : Nat) (g : Gate) :
    (paddedGateFormula i g).length=4 := by
  cases g <;> rfl

theorem padded_gate_mem (i : Nat) (g : Gate) (c : Clause) :
    c∈paddedGateFormula i g ↔ c∈gateFormula i g := by
  cases g with
  | constant b => simp [paddedGateFormula,gateFormula]
  | unary j f => simp [paddedGateFormula]
  | binary j k f => rfl

def paddedConstraints (n : Nat) : List Gate→Formula
  | [] => []
  | g::gs => paddedGateFormula n g++paddedConstraints (n+1) gs

theorem padded_length (n : Nat) (gs : List Gate) :
    (paddedConstraints n gs).length=4*gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih =>
    simp only [paddedConstraints,List.length_append,padded_gate_length,ih,List.length_cons,Nat.mul_succ]
    omega

theorem padded_mem (n : Nat) (gs : List Gate) (c : Clause) :
    c∈paddedConstraints n gs ↔ c∈constraints n gs := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih =>
    simp only [paddedConstraints,constraints,List.mem_append,padded_gate_mem,ih]

theorem padded_width (n : Nat) (gs : List Gate) :
    ∀ c∈paddedConstraints n gs,c.length≤3 :=
  fun c hc => constraints_width n gs c ((padded_mem n gs c).mp hc)

theorem padded_bounded {n : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded n f) (wf : WellFormed n gs) :
    BooleanPolynomial.Bounded (n+gs.length) (f++paddedConstraints n gs) := by
  have fit := BooleanPolynomial.Calculus.Closure.extension_cnf_bounded bd wf
    (Nat.le_refl (n+gs.length))
  intro c hc l hl
  apply fit c ?_ l hl
  rcases List.mem_append.mp hc with a|b
  · exact List.mem_append_left _ a
  · exact List.mem_append_right _ ((padded_mem n gs c).mp b)

theorem padded_conservative {n : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded n f) (wf : WellFormed n gs) :
    Satisfiable (f++paddedConstraints n gs) ↔ Satisfiable f := by
  have e : Satisfiable (f++paddedConstraints n gs) ↔ Satisfiable (f++constraints n gs) := by
    constructor <;> rintro ⟨a,ha⟩ <;> refine ⟨a,?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with p|q
      · exact ha c (List.mem_append_left _ p)
      · exact ha c (List.mem_append_right _ ((padded_mem n gs c).mpr q))
    · intro c hc
      rcases List.mem_append.mp hc with p|q
      · exact ha c (List.mem_append_left _ p)
      · exact ha c (List.mem_append_right _ ((padded_mem n gs c).mp q))
  exact e.trans (extension_conservative bd wf)

theorem padded_append (n : Nat) (gs hs : List Gate) :
    paddedConstraints n (gs++hs)=paddedConstraints n gs++paddedConstraints (n+gs.length) hs := by
  induction gs generalizing n with
  | nil => simp [paddedConstraints]
  | cons g gs ih =>
    simp [paddedConstraints,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm 1 gs.length]

theorem padded_block_at (n : Nat) (gs : List Gate) (i j : Nat)
    (hi : i<gs.length) (hj : j<4) :
    (paddedConstraints n gs)[4*i+j]'(by rw [padded_length]; omega)=
      (paddedGateFormula (n+i) gs[i])[j]'(by rw [padded_gate_length]; exact hj) := by
  induction gs generalizing n i with
  | nil => simp at hi
  | cons g gs ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,paddedConstraints,Nat.add_zero,List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [padded_gate_length]; exact hj)]
    | succ i =>
      have h : i<gs.length := by simp at hi; omega
      have off : 4*(i+1)+j=4+(4*i+j) := by omega
      have ge : (paddedGateFormula n g).length≤4*(i+1)+j := by rw [padded_gate_length]; omega
      simp only [paddedConstraints,List.getElem_cons_succ]
      rw [List.getElem_append_right ge]
      have idx : 4*(i+1)+j-(paddedGateFormula n g).length=4*i+j := by rw [padded_gate_length]; omega
      have ix : n+(i+1)=n+1+i := by omega
      simp only [idx,ix]
      exact ih (n+1) i h

theorem padded_literal_append (f g : Formula) : literalCount (f++g)=literalCount f+literalCount g := by
  simp [literalCount,List.flatten_append]

theorem padded_literal_count (n : Nat) (gs : List Gate) :
    literalCount (paddedConstraints n gs)≤12*gs.length := by
  induction gs generalizing n with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have head : literalCount (paddedGateFormula n g)≤12 := by
      cases g <;> simp [literalCount,paddedGateFormula,gateFormula]
    have tail := ih (n+1)
    rw [paddedConstraints,padded_literal_append,List.length_cons,Nat.mul_succ]
    omega

theorem padded_code_size {n : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded n f) (wf : WellFormed n gs) :
    (formulaCode (f++paddedConstraints n gs)).length≤
      (2*(n+gs.length)+4)*(literalCount f+12*gs.length)+f.length+4*gs.length := by
  have fit := padded_bounded bd wf
  have h := formula_length_le (f++paddedConstraints n gs) (n+gs.length) (fun l hl => by
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hl
    exact Nat.le_of_lt (fit c hc l hm))
  rw [padded_literal_append,List.length_append,padded_length] at h
  have mul := Nat.mul_le_mul_left (2*(n+gs.length)+4)
    (Nat.add_le_add_left (padded_literal_count n gs) (literalCount f))
  omega

/-- Preserve the actual source resolution rows under duplication of
the gate clauses. All references are remapped by the already
verified chronological embedding; the number of steps is exact. -/
theorem padded_refutation {n : Nat} {f t : Formula} {gs : List Gate} {ss : List Step}
    (ok : run (f++constraints n gs) ss=some t) (empty : []∈t) :
    ∃ ts out,run (f++paddedConstraints n gs) ts=some out ∧ ts.length=ss.length ∧ []∈out := by
  have inc : ∀ c∈f++constraints n gs,c∈f++paddedConstraints n gs := by
    intro c hc
    rcases List.mem_append.mp hc with a|b
    · exact List.mem_append_left _ a
    · exact List.mem_append_right _ ((padded_mem n gs c).mpr b)
  obtain ⟨ts,out,_,step,len,more⟩ := embed_run_exact inc ok
  exact ⟨ts,out,step,len,more [] empty⟩

end PvsNP.CNF.ExtendedResolution.Trace
