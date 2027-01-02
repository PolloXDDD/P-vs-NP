import PvsNP.BooleanPCAdditiveER

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.ERWidthTest
open Degree
open ParityProjection (value words)
open PvsNP.CircuitCNF (Gate)
open VariableElimination (strip resolve)

-- Repeated pivot occurrences are deliberately retained.
def pos : Clause := [⟨0,true⟩,⟨0,true⟩,⟨1,false⟩]
def neg : Clause := [⟨0,false⟩,⟨0,false⟩,⟨2,true⟩]
def result := resolve 0 pos neg

example : clauseWidth pos=2 := by decide
example : clauseWidth neg=2 := by decide
example : clauseWidth result=2 := by decide
example : ResolutionProof.valid 0 pos neg=true := by decide

def identityCheck : Bool :=
  (words 3).all fun a =>
    let l := mul (reduce (clauseFalse 3 pos)) (reduce (clauseFalse 3 (strip 0 neg)))
    let r := mul (reduce (clauseFalse 3 neg)) (reduce (clauseFalse 3 (strip 0 pos)))
    odd (eval a (reduce (l++r)))==odd (eval a (reduce (clauseFalse 3 result)))

example : identityCheck=true := by decide

-- Actual ER certificate with a fresh identity gate y=x. Both
-- gate-definition rows participate in the three-step refutation.
def f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def N := (formulaCode f).length
def cert : ExtendedResolution.Certificate :=
  ⟨[⟨1,0,0,2⟩],[⟨0,0,3⟩,⟨0,2,1⟩,⟨N,4,5⟩]⟩
def out : Formula := (ResolutionProof.run (cert.extended N f) cert.steps).getD []

example : ExtendedResolution.verifyWord f (ExtendedResolution.encode cert)=true := by decide
theorem checked : ExtendedResolution.verify f cert=true := by decide

theorem width2 : ERWidth f cert 2 := by
  have check : out.all (fun c => decide (clauseWidth c≤2))=true := by decide
  exact ⟨out,by decide,fun c hc => of_decide_eq_true (List.all_eq_true.mp check c hc)⟩

example : Derivable (N+cert.records.length) 4
    (polynomialInputs (N+cert.records.length) (cert.extended N f))
    (constant (N+cert.records.length) 1) :=
  er_width_derivation checked width2

example : nonlinearCount cert.gates=0 := by decide

theorem eliminated : Derivable 1 (2*2+2*nonlinearCount cert.gates+1)
    (polynomialInputs 1 f) (constant 1 1) := by
  apply er_additive_derivation (W := 2) (by decide) _ (by decide) _ checked width2
  · intro c hc l hl
    simp [f] at hc
    rcases hc with rfl|rfl <;> simp at hl <;> subst l <;> decide
  · intro c hc
    apply Nat.le_trans (scope_le_width c)
    simp [f] at hc
    rcases hc with rfl|rfl <;> decide

-- Actual degree-three numbered PC proof with the same identity
-- gate, using both polarities. The new additive budget is 4.
def pcCert : ExtendedPC.Certificate :=
  ⟨[⟨1,0,0,2⟩],[.input 0,.input 1,.input 2,.input 3,
    .multiply 1 ⟨N,false⟩,.add 2 4,.multiply 0 ⟨N,true⟩,.add 3 6,.add 5 7]⟩

example : ExtendedPC.verify f pcCert=true := by decide

example : Derivable 1 (4+2*nonlinearCount pcCert.gates)
    (polynomialInputs 1 f) (constant 1 1) := by
  apply extended_pc_additive_derivation _ (by decide) _ (by decide)
  · intro c hc l hl
    simp [f] at hc
    rcases hc with rfl|rfl <;> simp at hl <;> subst l <;> decide
  · intro c hc
    simp [f] at hc
    rcases hc with rfl|rfl <;> decide

-- Whole-row substitution is sharper than multiplying the global wire
-- degree by the number of source variables. The three nonlinear
-- gates share earlier output values.
def gs : List Gate :=
  [.binary 0 1 (· && ·),.binary 3 2 (· && ·),.binary 3 4 (· && ·)]
def row : Poly := mul (varPoly 6 4) (varPoly 6 5)++constant 6 2

def circuitCheck : Bool :=
  let p := circuitSub 3 6 3 gs row
  degreeOK 3 (2+nonlinearCount gs) p &&
    (words 3).all fun a =>
      odd (eval a p)==odd (eval (liftedRun 3 6 3 gs a) row)

example : circuitCheck=true := by decide

def main : IO Unit := do
  unless identityCheck && circuitCheck do throw (IO.userError "width simulation identity")
  unless ExtendedResolution.verify f cert do throw (IO.userError "actual ER refutation")
  IO.println "Eight repeated-pivot identity checks; both parents have three occurrences and distinct width two."
  IO.println s!"Accepted identity-gate ER certificate: {cert.steps.length} actual steps, {(ExtendedResolution.encode cert).length} bits, {out.length} stored clauses; width two."
  IO.println "Same proof kernel-transferred to degree four without new gates and then original dimension one at additive degree five."
  IO.println "Eight shared-gate whole-row pullback checks; 9-step actual degree-three certificate also eliminated at degree four."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.ERWidthTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.ERWidthTest.main
