import PvsNP.BooleanPCWireCountExact

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CountTest
open Degree
open PvsNP.CircuitCNF (Gate WellFormed)
open ParityProjection (value words)

def tables : List Gate :=
  [.constant false,.constant true]++
  ((words 2).map fun w => Gate.unary 0 (fun x => value w (if x then 1 else 0)))++
  ((words 4).flatMap fun w =>
    [Gate.binary 0 1 (fun x y => value w (2*(if x then 1 else 0)+(if y then 1 else 0))),
     Gate.binary 0 0 (fun x y => value w (2*(if x then 1 else 0)+(if y then 1 else 0)))])

-- One source polynomial that uses the overwritten output in multiple
-- terms, with arbitrary odd/even integer coefficients.
def row : Poly := constant 3 2++[(variableMask 3 2,-3)]++
  mul (varPoly 3 0) (varPoly 3 2)++mul (varPoly 3 1) (varPoly 3 2)

def gateCheck : Bool :=
  tables.all fun g =>
    let output := substituteGate 3 2 g row
    degreeOK 3 (2+nonlinearCharge g) output &&
      (words 3).all fun a =>
        odd (eval a output)==odd (eval (a.set 2 (g.eval (value a))) row)

example : gateCheck=true := by decide

-- The last gate shares both of its nonlinear predecessors.
-- The forward profile adds 2+3=5, but the actual degree is 3.
def shared : List Gate :=
  [.binary 0 1 (· && ·),.binary 3 2 (· && ·),.binary 3 4 (· && ·)]

def affineChain : List Gate :=
  (List.range 10).map fun k => Gate.binary (if k=0 then 0 else 3+k-1) 1 Bool.xor

def balanced : List Gate :=
  [.binary 0 1 (· && ·),.binary 2 3 (· && ·),.binary 4 5 (· && ·)]

example : nonlinearCount shared=3 := by decide
example : networkDegrees 3 shared 5=5 := by decide
example : depthNetwork 3 (fun _ => 0) shared 5=3 := by decide
example : (networkPolys 3 shared 5).length=1 := by decide
example : weight ((networkPolys 3 shared 5).head!).1=3 := by decide
example : nonlinearCount affineChain=0 := by decide
example : depthNetwork 3 (fun _ => 0) affineChain 12=0 := by decide
example : nonlinearCount balanced=3 := by decide
example : depthNetwork 4 (fun _ => 0) balanced 6=2 := by decide
example : weight ((networkPolys 4 balanced 6).head!).1=4 := by decide

def circuitCheck (n : Nat) (gs : List Gate) : Bool :=
  let m := n+gs.length
  (words n).all fun a =>
    (List.range m).all fun i =>
      let p := chargedWires n m n gs i
      degreeOK n (1+nonlinearCount gs) p &&
      (odd (eval a p)==PvsNP.CircuitCNF.run n (value a) gs i) &&
      (odd (eval a p)==odd (eval a (networkPolys n gs i))) &&
      degreeOK n (1+nonlinearCount gs) (networkPolys n gs i)

example : circuitCheck 3 shared=true := by decide
example : circuitCheck 4 balanced=true := by decide

example : degreeOK 3 4 (networkPolys 3 shared 5)=true := by
  exact forward_wire_count_cap (by simp [WellFormed,shared,Gate.valid] : WellFormed 3 shared) 5

-- Actual checker: the previously accepted identity-gate fixture is
-- not charged as nonlinear; the depth and count results are
-- structural, not a claim that every formula needs nonlinear gates.
def f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def N := (formulaCode f).length
def p : ExtendedPC.Certificate :=
  ⟨[⟨1,0,0,2⟩],[.input 0,.input 1,.input 2,.input 3,
    .multiply 1 ⟨N,false⟩,.add 2 4,.multiply 0 ⟨N,true⟩,.add 3 6,.add 5 7]⟩

example : ExtendedPC.verify f p=true := by decide
example : nonlinearCount p.gates=0 := by decide

def main : IO Unit := do
  unless gateCheck do throw (IO.userError "gate pullback")
  unless circuitCheck 3 shared && circuitCheck 4 balanced && circuitCheck 3 affineChain do
    throw (IO.userError "network pullback")
  IO.println "38 gate tables, 304 pointwise pullbacks of a signed degree-two row."
  IO.println s!"Shared nonlinear network: count {nonlinearCount shared}, forward profile {networkDegrees 3 shared 5}, actual degree 3."
  IO.println s!"Balanced network: count {nonlinearCount balanced}, depth {depthNetwork 4 (fun _ => 0) balanced 6}, degree 4; ten affine gates: count and depth zero."
  IO.println "264 wire/assignment comparisons across all three networks; actual identity-gate certificate accepted at zero nonlinear charge."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CountTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.CountTest.main
