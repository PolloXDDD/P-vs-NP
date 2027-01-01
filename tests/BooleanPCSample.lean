import PvsNP.BooleanPCSampleExistence

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SampleTest
open Degree
open ParityProjection (words)

def repeated : Formula :=
  [[⟨0,true⟩,⟨0,true⟩,⟨0,true⟩],[⟨0,false⟩,⟨0,false⟩,⟨0,false⟩]]

-- The two selected clause positions have no private neighbor;
-- repeated indices inside a clause don't count multiple times.
theorem repeated_not_expanding : ¬BoundaryExpansion 1 repeated 2 1 2 := by
  intro h
  have e := h [0,1] (by simp [SmallSet,repeated])
  rw [boundary_count_filter (by decide : ([0,1] : List Nat).Nodup)] at e
  exact (by decide : ¬1*([0,1] : List Nat).length≤2*((List.range 1).filter fun x =>
    incidence repeated [0,1] x==1).length) e

example : badSample 1 2 2 repeated=true :=
  failed_expansion_bad_sample (by decide : repeated∈formulaPool 1 2) repeated_not_expanding

example : ∃ n f,n≤1799^4*5^20*(3+1)^20 ∧ BooleanPolynomial.Bounded n f ∧
    (∀ c∈f,c.length=3) ∧ f.length=6*n ∧ ¬Satisfiable f ∧
    (∀ ss,Calculus.verify n 3 f ss=false) ∧ detect n 3 f=false :=
  width_three_quantitative 3

def testSample (n m : Nat) : IO (Nat × Nat × Nat) := do
  let fs := formulaPool n m
  unless fs.length==(8*n^3)^m do
    throw (IO.userError "sample-space cardinality")
  let mut checks := 0
  for a in words n do
    unless (fs.filter (formulaSat a)).length==(7*n^3)^m do
      throw (IO.userError "fixed-assignment exact count")
    checks := checks+1
  for s in words m do
    for h in words n do
      unless (fs.filter (containedEvent s h)).length==
          (8*(weight h)^3)^(weight s)*(8*n^3)^(m-weight s) do
        throw (IO.userError "selected-neighbor event count")
      checks := checks+1
  let mut unionChecks := 0
  for r in List.range (m+1) do
    let actual := (fs.filter (badSample n m r)).length
    let grouped := ((badGroups r).map fun g => groupContribution n m g.1 g.2).sum
    unless actual≤badBound n m r && grouped==badBound n m r do
      throw (IO.userError "bad-event union count")
    unionChecks := unionChecks+1
  let mut incidenceChecks := 0
  for f in fs do
    for s in words m do
      let is := maskVariables s
      let ns := neighbors n f is
      let bs := (List.range n).filter fun x => incidence f is x==1
      unless 2*ns.length≤3*is.length+bs.length do
        throw (IO.userError "incidence inequality")
      if 2*bs.length<is.length then
        unless badSample n m is.length f do
          throw (IO.userError "missed expansion failure")
      incidenceChecks := incidenceChecks+1
  IO.println s!"n={n}, m={m}: {fs.length} formulas, {checks} exact counts, {unionChecks} union checks, {incidenceChecks} incidence checks"
  return (checks,unionChecks,incidenceChecks)

def main : IO Unit := do
  let mut total := (0,0,0)
  for (n,m) in [(1,1),(1,2),(1,3),(2,1),(2,2)] do
    let (a,b,c) ← testSample n m
    total := (total.1+a,total.2.1+b,total.2.2+c)
  IO.println s!"Total: {total.1} exact counts, {total.2.1} union checks, {total.2.2} incidence checks"
  for r in List.range 12 do
    unless (sampleBase r)^4≤1799^4*(r+1)^20 do
      throw (IO.userError "sample-size polynomial inequality")
  IO.println "12 exact large-integer sample-size inequalities"

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SampleTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SampleTest.main
