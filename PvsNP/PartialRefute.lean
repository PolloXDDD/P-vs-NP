import PvsNP.PartialControl

/-! Composable local refutations. External programs can propose a
case split; each branch must be independently established. A branch
need not follow the deterministic search's chosen query. -/
set_option autoImplicit false
namespace PvsNP.PartialControl
open SynthesisSamples SynthesisTable

def Refutes {q : Nat} (hq : 0<q) (p : Partial q) (ss : List Sample) : Prop :=
  ∀ t : Table q, Extends p t → ¬ Fits hq t ss

theorem refutes_fail {q : Nat} (hq : 0<q) {p : Partial q} {ss : List Sample}
    (h : inspect hq p ss=.fail) : Refutes hq p ss :=
  fun _ he => fail_sound hq he ss h

/-- A single fully determined erroneous trace excludes all extensions,
    regardless of how other samples are ordered. -/
theorem refutes_trace {q : Nat} (hq : 0<q) {p : Partial q} {ss : List Sample}
    {s : Sample} (mem : s ∈ ss) {b : Option Bool}
    (done : evaluate hq p s=.done b) (bad : b≠some s.label) : Refutes hq p ss := by
  intro t he fit
  have eq := done_sound hq he s.word s.time {state := ⟨0,hq⟩} b done
  exact bad (eq.symm.trans (fit s mem))

/-- Complete branching at an arbitrary unassigned table entry covers
    every total extension. No independence between other entries is
    assumed, and the sample clocks do not change. -/
theorem refutes_split {q : Nat} (hq : 0<q) {p : Partial q} {ss : List Sample}
    (k : Key q) (branches : ∀ i, Refutes hq (fill p k i) ss) : Refutes hq p ss := by
  intro t he fit
  exact branches (lookup t k) t (fill_extends he) fit

theorem refutes_search {q : Nat} (hq : 0<q) {p : Partial q} {ss : List Sample}
    {n : Nat} (fuel : (unknowns p).length≤n)
    (h : search hq ss n p=false) : Refutes hq p ss := by
  intro t he fit
  have yes := search_complete hq ss n p fuel he fit
  rw [h] at yes
  contradiction

theorem refutes_empty_trial {r horizon : Nat} (hr : 0<r) {ss : List Sample}
    (valid : ∀ s ∈ ss, (r<s.word.length ∧ s.word.length≤horizon) ∧
      s.time=(budget r).atSize s.word.length ∧ (CNF.LanguageOfCNF s.word ↔ s.label=true))
    (refute : Refutes hr (empty r) ss) : CNF.CNFTrial r horizon := by
  apply SynthesisSamples.unsat_implies_trial hr ss valid
  intro sat
  obtain ⟨p,fit⟩ := (SynthesisSamples.compile_correct hr ss).mp sat
  obtain ⟨t,eq⟩ := program_surjective p
  apply refute t (fun k i h => by simp [empty] at h)
  intro s hs
  rw [eq]
  exact fit s hs

end PvsNP.PartialControl
