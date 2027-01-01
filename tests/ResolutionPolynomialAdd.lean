import PvsNP.ResolutionPolynomialAddStep

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.PolynomialAddTest
open BooleanPolynomial (Poly eval)
open BooleanPolynomial.Calculus (reduce)
open BooleanPolynomial.Degree (odd)
open PvsNP.CircuitCNF (constraints WellFormed)
open ParityProjection (words value)

def x : Bits := [true,false,false]
def y : Bits := [false,true,false]
def z : Bits := [false,false,true]
def p : Poly := [(x,1),(y,1)]
def q : Poly := [(x,1),(z,1)]
def r : Poly := reduce (p++q)

theorem pf : BooleanPolynomial.Fits 3 p := by
  intro t ht
  simp [p] at ht
  rcases ht with rfl|rfl <;> decide

theorem qf : BooleanPolynomial.Fits 3 q := by
  intro t ht
  simp [q] at ht
  rcases ht with rfl|rfl <;> decide

def u : Nat := 3
def v : Nat := u+(rowGates u p).length
def a := allocatedRow u p
def b := allocatedRow v q
def oldGates := rowGates u p++rowGates v q
def fresh := u+oldGates.length
-- These are the two explicitly given old zero units. The addition
-- theorem may derive a new one, but never appends it as a premise.
def oldDB : Formula := constraints u (rowGates u p)++
  (constraints v (rowGates v q)++[wireUnit a.output false,wireUnit b.output false])

theorem a_proved : a.Proved oldDB 3 p := by
  refine ⟨allocated_row_covered pf (fun c hc => List.mem_append_left _ hc),?_⟩
  intro c hc
  have e : c=wireUnit a.output false := by simpa using hc
  subst c
  exact ⟨_,List.mem_append_right _ (List.mem_append_right _ (by simp)),fun _ h => h⟩

theorem b_proved : b.Proved oldDB 3 q := by
  refine ⟨allocated_row_covered qf (fun c hc => List.mem_append_right _ (List.mem_append_left _ hc)),?_⟩
  intro c hc
  have e : c=wireUnit b.output false := by simpa using hc
  subst c
  exact ⟨_,List.mem_append_right _ (List.mem_append_right _ (by simp)),fun _ h => h⟩

theorem ae : a.Earlier fresh := by
  apply (allocated_row_earlier u p).mono
  decide
theorem be : b.Earlier fresh := by
  apply (allocated_row_earlier v q).mono
  decide

def rows : List Poly := [p,q]
def wires : List RowWires := [a,b]

theorem table : RowTable oldDB 3 fresh rows wires := by
  refine ⟨rfl,?_⟩
  intro i t ht
  cases i with
  | zero =>
    have e : t=p := (Option.some.inj ht).symm
    subst t
    exact ⟨a,rfl,pf,a_proved,ae⟩
  | succ i =>
    cases i with
    | zero =>
      have e : t=q := (Option.some.inj ht).symm
      subst t
      exact ⟨b,rfl,qf,b_proved,be⟩
    | succ i =>
      change none=some t at ht
      contradiction

/-- The actual source row indices and degree check are used. -/
example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
    WellFormed fresh gs ∧ gs.length≤addGateCost 3 4 r.length ∧
    run (oldDB++constraints fresh gs) ss=some out ∧
    ss.length≤addProofCost 3 4 r.length ∧
    RowTable out 3 (fresh+gs.length) (rows++[r]) (wires++[w]) :=
  simulate_add_step (f := []) (d := 1) (i := 0) (j := 1) (p := p) (q := q)
    (by decide) table rfl rfl (by decide)

/-- Both source references may intentionally name the same row. -/
example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
    WellFormed fresh gs ∧ gs.length≤addGateCost 3 4 0 ∧
    run (oldDB++constraints fresh gs) ss=some out ∧
    ss.length≤addProofCost 3 4 0 ∧
    RowTable out 3 (fresh+gs.length) (rows++[[]]) (wires++[w]) := by
  exact simulate_add_step (f := []) (d := 1) (i := 0) (j := 0) (p := p) (q := p) (r := [])
    (by decide) table rfl rfl (by decide)

def emptyDB : Formula := constraints 0 [.constant false,.constant false,.constant false]

theorem emptyBlock0 : BlockRows emptyDB true 0 [] := by
  apply block_rows
  intro c hc
  change c∈[wireUnit 0 false] at hc
  exact List.mem_append_left _ hc

theorem emptyBlock1 : BlockRows emptyDB true 1 [] := by
  apply block_rows
  intro c hc
  change c∈[wireUnit 1 false] at hc
  exact List.mem_append_right _ (List.mem_append_left _ hc)

theorem emptyBlock2 : BlockRows emptyDB true 2 [] := by
  apply block_rows
  intro c hc
  change c∈[wireUnit 2 false] at hc
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))

example : PinProof emptyDB 2 false (concatZeroCost 0) :=
  xor_concat_zero emptyBlock0 emptyBlock1 emptyBlock2 emptyBlock0.1 emptyBlock1.1

def main : IO Unit := do
  unless (BooleanPolynomial.Calculus.next 3 1 [] rows (.add 0 2)).isNone &&
      (BooleanPolynomial.Calculus.next 3 0 [] rows (.add 0 1)).isNone do
    throw (IO.userError "invalid source reference or degree cap")
  unless oldGates.length==14 && (addBase fresh a b p q).length==12 &&
    a.output==9 && b.output==16 && (addResult fresh a b p q).output==28 do
    throw (IO.userError "gate allocation")
  let mut satisfying := 0
  for bits in words 3 do
    let allGates := oldGates++addBase fresh a b p q
    let vals := PvsNP.CircuitCNF.run u (value bits) allGates
    let result := addResult fresh a b p q
    unless vals a.output==odd (eval bits p) &&
      vals b.output==odd (eval bits q) &&
      vals result.output==odd (eval bits r) do
      throw (IO.userError "polynomial row output")
    if !vals a.output && !vals b.output then
      satisfying := satisfying+1
      unless !vals result.output do throw (IO.userError "zero addition")
    let aliasGates := oldGates++addBase fresh a a p p
    let aliasVals := PvsNP.CircuitCNF.run u (value bits) aliasGates
    unless !(aliasVals (addResult fresh a a p p).output) do
      throw (IO.userError "alias addition")
  unless satisfying==2 do throw (IO.userError "conditional models")
  IO.println "Kernel-checked actual add steps, chronological table append, repeated source reference."
  IO.println "26 actual base gates and 8 assignments, including 2 satisfying old zero units; alias addition cancels on all 8."

end PvsNP.CNF.ResolutionProof.PolynomialAddTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.PolynomialAddTest.main
