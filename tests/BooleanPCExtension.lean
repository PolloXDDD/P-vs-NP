import PvsNP.BooleanPCExtensionPinnedSize

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.ExtensionTest
open Degree
open PvsNP.CircuitCNF (Gate WellFormed gateFormula constraints run)
open ParityProjection (value words)

def tables : List Gate :=
  [.constant false,.constant true] ++
  ((words 2).map fun w => Gate.unary 0 (fun x => value w (if x then 1 else 0))) ++
  ((words 4).flatMap fun w =>
    [Gate.binary 0 1 (fun x y => value w (2*(if x then 1 else 0)+(if y then 1 else 0))),
     Gate.binary 0 0 (fun x y => value w (2*(if x then 1 else 0)+(if y then 1 else 0)))])

def demo : List Gate := [.binary 0 1 (· && ·),.unary 2 (! ·)]
def repeated : List Gate := [.binary 0 0 Bool.xor,.binary 1 1 (· || ·)]

example : WellFormed 2 demo := by simp [demo,WellFormed,Gate.valid]
example : WellFormed 1 repeated := by simp [repeated,WellFormed,Gate.valid]

example : ∃ ss,exportProof 4 3 (wrongOutputFormula 2 (fun _ => false) demo 3++constraints 2 demo)=some ss ∧
    Calculus.verify 4 3 (wrongOutputFormula 2 (fun _ => false) demo 3++constraints 2 demo) ss=true := by
  apply pinned_wrong_output_export
  · simp [demo,WellFormed,Gate.valid]
  · decide
  · decide

example : Satisfiable ([[⟨0,true⟩]] : Formula) ↔
    ∃ w : Bits,w.length=4 ∧ ZeroModel w (extensionInputs 4 2 [[⟨0,true⟩]] demo) := by
  apply extension_sat_iff
  · intro c hc l hl
    simp at hc
    subst c
    simp at hl
    subst l
    decide
  · simp [demo,WellFormed,Gate.valid]
  · decide

def main : IO Unit := do
  let mut gateChecks := 0
  let mut derivativeChecks := 0
  let mut liftChecks := 0
  let mut proofChecks := 0
  for g in tables do
    let p := gateEquation 3 2 g
    unless degreeOK 3 2 p && p.length≤5 do throw (IO.userError "gate polynomial cap or size")
    for a in words 3 do
      unless odd (eval a p)==Bool.xor (value a 2) (g.eval (value a)) &&
          (odd (eval a p)==false)==formulaSat a (gateFormula 2 g) &&
          odd (eval a (clauseSum 3 (gateFormula 2 g)))==odd (eval a p) do
        throw (IO.userError "gate equation semantics")
      gateChecks := gateChecks+1
      for i in List.range 3 do
        let q := booleanDerivative i p
        unless degreeOK 3 1 q &&
          odd (eval a q)==Bool.xor (odd (eval (a.set i false) p)) (odd (eval (a.set i true) p)) do
          throw (IO.userError "Boolean derivative")
        derivativeChecks := derivativeChecks+1
  for (start,gs) in [(2,demo),(1,repeated),(1,[Gate.constant true,Gate.unary 1 (! ·),Gate.binary 0 2 (· && ·)])] do
    let m := start+gs.length
    let out := m-1
    for w in words start do
      let a := value w
      let full := assignmentBits m (run start a gs)
      unless (List.range start).all (fun i => value full i==a i) &&
        (gateEquations m start gs).all (fun p => odd (eval full p)==false) &&
        formulaSat full (constraints start gs) do
        throw (IO.userError "conservative lift")
      liftChecks := liftChecks+1
      let wrong := wrongOutputFormula start a gs out++constraints start gs
      let some ss := exportProof m 3 wrong | throw (IO.userError "pinned output refutation")
      unless Calculus.verify m 3 wrong ss do throw (IO.userError "exported proof rejected")
      proofChecks := proofChecks+1
  IO.println s!"{tables.length} gate tables, {gateChecks} pointwise gate/row-sum checks, {derivativeChecks} derivative checks"
  IO.println s!"{liftChecks} exact extension lifts, {proofChecks} exported degree-three pinned-circuit refutations"

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.ExtensionTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.ExtensionTest.main
