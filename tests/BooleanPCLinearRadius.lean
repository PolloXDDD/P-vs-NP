import PvsNP.BooleanPCLinearBarrier

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.LinearRadiusTest
open Degree
open Affine.Union (binom)

example : radiusConstant=364791569817010176 := by decide

example : degreeFloor (4*radiusConstant*5)=5 := by decide

-- The quantified existence theorem is instantiated without
-- enumerating the astronomical finite sample.
example :
    ∃ f,BooleanPolynomial.Bounded (4*radiusConstant*5) f ∧
      (∀ c∈f,c.length=3) ∧ f.length=6*(4*radiusConstant*5) ∧ ¬Satisfiable f ∧
      (∀ d,d<5 → ∀ ss,Calculus.verify (4*radiusConstant*5) d f ss=false) ∧
      (∀ d,d<5 → detect (4*radiusConstant*5) d f=false) := by
  have e := width_three_linear_family (n := 4*radiusConstant*5) (by decide)
  rw [show degreeFloor (4*radiusConstant*5)=5 by decide] at e
  exact e

def main : IO Unit := do
  let mut binomialChecks := 0
  for n in List.range 11 do
    for k in List.range (n+2) do
      let c := (weightMasks n k).length
      unless c==binom n k && factorial k*c≤n^k && c*k^k≤(4*n)^k do
        throw (IO.userError "mask count inequality")
      binomialChecks := binomialChecks+1
  let mut factorialChecks := 0
  for k in List.range 101 do
    unless (k+1)^k≤3*k^k && k^k≤3^k*factorial k do
      throw (IO.userError "factorial growth")
    factorialChecks := factorialChecks+1
  let mut geometricChecks := 0
  for r in List.range 65 do
    unless 4*((List.range r).map fun j => 8^(r-(j+1))).sum≤8^r do
      throw (IO.userError "geometric bound")
    geometricChecks := geometricChecks+1
  let mut groupChecks := 0
  for n in [1,2] do
    for k in [1,2,3,4] do
      for h in List.range (2*k+1) do
        unless (weightMasks (6*n) k).length*(weightMasks n h).length*h^(3*k)≤
            768^k*n^(k+h)*k^(2*k-h) do
          throw (IO.userError "sharper group inequality")
        groupChecks := groupChecks+1
  let mut basisChecks := 0
  for n in List.range 11 do
    for d in List.range (n+1) do
      let size := (basis n d).length
      for l in List.range (d+1) do
        unless 2^l≤size do throw (IO.userError "basis lower bound")
        basisChecks := basisChecks+1
  IO.println s!"{binomialChecks} exact binomial counts and entropy inequalities"
  IO.println s!"{factorialChecks} factorial inequalities, {geometricChecks} geometric inequalities"
  IO.println s!"{groupChecks} group inequalities, {basisChecks} basis lower bounds"
  IO.println s!"Explicit boundary-radius denominator C={radiusConstant}"

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.LinearRadiusTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.LinearRadiusTest.main
