import PvsNP.BooleanPCExtensionPropagation

/-! As a proof-theoretic application, a wrong output asserted for
a completely pinned ordered circuit has a degree-two derivation
with gate equations, and a degree-three refutation in the existing
CNF calculus. The input pins are explicit premises, not guessed. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed run constraints)

def inputPins (start : Nat) (a : Nat→Bool) : Formula :=
  (List.range start).map fun i => [⟨i,a i⟩]

def wrongOutputFormula (start : Nat) (a : Nat→Bool) (gs : List Gate) (out : Nat) : Formula :=
  inputPins start a ++ [[⟨out,!(run start a gs out)⟩]]

theorem pins_bounded {m start : Nat} (a : Nat→Bool) (sm : start≤m) :
    BooleanPolynomial.Bounded m (inputPins start a) := by
  intro c hc l hl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  simp at hl
  subst l
  exact Nat.lt_of_lt_of_le (List.mem_range.mp hi) sm

theorem wrong_output_bounded {m start out : Nat} {gs : List Gate} (a : Nat→Bool)
    (bound : start+gs.length≤m) (outlt : out<start+gs.length) :
    BooleanPolynomial.Bounded m (wrongOutputFormula start a gs out) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with left|right
  · exact pins_bounded a (by omega) c left l hl
  · simp at right
    subst c
    simp at hl
    subst l
    change out<m
    omega

theorem wrong_output_scope (start out : Nat) (a : Nat→Bool) (gs : List Gate) :
    ∀ c∈wrongOutputFormula start a gs out,(InterfaceTable.clauseScope c).length≤1 := by
  intro c hc
  have len : c.length=1 := by
    rcases List.mem_append.mp hc with left|right
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
      rfl
    · simp at right
      subst c
      rfl
  have le := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
    (fun x hx => List.mem_eraseDups.mp hx)
  simpa [InterfaceTable.clauseScope,len] using le

theorem pinned_wrong_output_derivation {m start out : Nat} {gs : List Gate}
    (a : Nat→Bool) (wf : WellFormed start gs) (bound : start+gs.length≤m)
    (outlt : out<start+gs.length) :
    Derivable m 2 (extensionInputs m start (wrongOutputFormula start a gs out) gs) (constant m 1) := by
  let f := wrongOutputFormula start a gs out
  let inputs := extensionInputs m start f gs
  have gates : ∀ p∈gateEquations m start gs,Derivable m 2 inputs p :=
    fun p hp => .input (List.mem_append_right _ hp) (gate_equations_cap m start gs p hp)
  have known : ∀ i<start,Derivable m 2 inputs (bitEquation m i (a i)) := by
    intro i hi
    apply bit_equation_input (by omega) (by decide)
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨[⟨i,a i⟩],List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩),rfl⟩
  have output := derive_run_values (d := 1) wf bound a gates known out outlt
  have wrong : Derivable m 2 inputs (bitEquation m out (!(run start a gs out))) := by
    apply bit_equation_input (by omega) (by decide)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_append_right _ (by simp),rfl⟩)
  cases e : run start a gs out
  · rw [e] at output wrong
    exact bit_equations_conflict (by omega) output wrong
  · rw [e] at output wrong
    exact bit_equations_conflict (by omega) wrong output

theorem pinned_wrong_output_detector {m start out : Nat} {gs : List Gate}
    (a : Nat→Bool) (wf : WellFormed start gs) (bound : start+gs.length≤m)
    (outlt : out<start+gs.length) :
    detect m 3 (wrongOutputFormula start a gs out++constraints start gs)=true := by
  have bd0 := wrong_output_bounded a bound outlt
  have bd : BooleanPolynomial.Bounded m (wrongOutputFormula start a gs out++constraints start gs) := by
    intro c hc l hl
    exact (List.mem_append.mp hc).elim (fun h => bd0 c h l hl)
      (fun h => constraints_bounded wf bound c h l hl)
  have orig := pinned_wrong_output_derivation a wf bound outlt
  apply derivable_refutation_detect bd _
    (extension_to_cnf wf bound (by decide : 3≤3) (orig.weaken (by decide)))
  intro c hc
  exact (List.mem_append.mp hc).elim
    (fun h => Nat.le_trans (wrong_output_scope start out a gs c h) (by decide))
    (constraints_scope_le_three start gs c)

theorem pinned_wrong_output_export {m start out : Nat} {gs : List Gate}
    (a : Nat→Bool) (wf : WellFormed start gs) (bound : start+gs.length≤m)
    (outlt : out<start+gs.length) :
    ∃ ss,exportProof m 3 (wrongOutputFormula start a gs out++constraints start gs)=some ss ∧
      Calculus.verify m 3 (wrongOutputFormula start a gs out++constraints start gs) ss=true := by
  obtain ⟨ss,run⟩ := export_complete (pinned_wrong_output_detector a wf bound outlt)
  exact ⟨ss,run,export_verified run⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
