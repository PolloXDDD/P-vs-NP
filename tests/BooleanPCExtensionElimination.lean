import PvsNP.BooleanPCExtensionDegreeBarrier

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.EliminationTest
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints)
open ParityProjection (value words)

def tables : List Gate :=
  [.constant false,.constant true] ++
  ((words 2).map fun w => Gate.unary 0 (fun x => value w (if x then 1 else 0))) ++
  ((words 4).flatMap fun w =>
    [Gate.binary 0 1 (fun x y => value w (2*(if x then 1 else 0)+(if y then 1 else 0))),
     Gate.binary 0 0 (fun x y => value w (2*(if x then 1 else 0)+(if y then 1 else 0)))])

def tableCheck : Bool :=
  tables.all fun g =>
    let p := gateWirePoly 2 (varPoly 2) g
    degreeOK 2 (gateWireDegree (fun _ => 1) g) p &&
      (words 2).all fun a => odd (eval a p)==g.eval (value a)

example : tableCheck=true := by decide

def chain (n : Nat) (f : Bool→Bool→Bool) : List Gate :=
  (List.range (n-1)).map fun i => Gate.binary (if i=0 then 0 else n+i-1) (i+1) f

def xorChain := chain 8 Bool.xor
def andChain := chain 8 (· && ·)

example : networkDegrees 8 xorChain 14=1 := by decide
example : networkDegrees 8 andChain 14=8 := by decide
example : (networkPolys 8 xorChain 14).length=8 := by decide
example : (networkPolys 8 andChain 14).length=1 := by decide
example : weight ((networkPolys 8 andChain 14).head!).1=8 := by decide

def chainCheck (gs : List Gate) : Bool :=
  (words 8).all fun a =>
    (List.range 15).all fun i =>
      odd (eval a (networkPolys 8 gs i))==
        PvsNP.CircuitCNF.run 8 (value a) gs i

-- Arbitrary integer coefficients include an even constant and
-- a negative odd coefficient. Both multiplier signs are tested.
def wireRep : Nat→Poly := fun i =>
  if i=0 then varPoly 2 0 else if i=1 then varPoly 2 1 else
    reduce (mul (varPoly 2 0) (varPoly 2 1)++constant 2 1)

def source : Poly := constant 3 2++[(variableMask 3 2,-3)]++varPoly 3 0

def substitutionCheck : Bool :=
  (words 2).all fun a =>
    let b := wireBits wireRep a 0 3
    odd (eval a (polySub 2 wireRep source))==odd (eval b source) &&
      [true,false].all fun sign =>
        odd (eval a (mul (polySub 2 wireRep source) (wireLiteral 2 wireRep ⟨2,sign⟩)))==
          odd (eval b (product 3 source ⟨2,sign⟩))

example : substitutionCheck=true := by decide

def f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def N := (formulaCode f).length
def p : ExtendedPC.Certificate :=
  ⟨[⟨1,0,0,2⟩],[.input 0,.input 1,.input 2,.input 3,
    .multiply 1 ⟨N,false⟩,.add 2 4,.multiply 0 ⟨N,true⟩,.add 3 6,.add 5 7]⟩

example : ExtendedPC.verify f p=true := by decide

theorem actual_elimination : Derivable 1 (1*(3+1)) (polynomialInputs 1 f) (constant 1 1) := by
  have wf : WellFormed N p.gates := by simp [p,ExtendedPC.Certificate.gates,ExtendedResolution.GateRecord.gate,WellFormed,Gate.valid,N]; decide
  have bd : BooleanPolynomial.Bounded 1 f := by
    intro c hc l hl
    simp [f] at hc
    rcases hc with rfl|rfl <;> simp at hl <;> subst l <;> decide
  have scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤1 := by
    intro c hc
    apply Nat.le_trans (scope_le_width c)
    simp [f] at hc
    rcases hc with rfl|rfl <;> decide
  apply bounded_checked_extension (start := N) (m := N+p.records.length) (gs := p.gates)
    (ss := p.steps) (d := 3) (k := 1) (by decide) wf (by decide) bd
  · intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact Nat.le_trans (scope c h) (by decide)
    · exact constraints_scope_le_three _ _ c h
  · exact fun c hc => Nat.le_trans (scope c hc) (by decide)
  · intro i
    change (if i=N then 1 else 1)≤1
    split <;> decide
  · decide

def main : IO Unit := do
  unless tableCheck && substitutionCheck do throw (IO.userError "wire substitution")
  unless chainCheck xorChain && chainCheck andChain do throw (IO.userError "network evaluation")
  IO.println "38 truth tables (including repeated inputs), 152 pointwise checks; integer-coefficient substitution and both multiplier signs."
  IO.println s!"Two 8-input networks: 256 assignments each, 15 wires; XOR degree {networkDegrees 8 xorChain 14}, AND degree {networkDegrees 8 andChain 14}."
  IO.println "Actual 9-instruction extended proof checked and eliminated into degree 4 on the single original coordinate."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.EliminationTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.EliminationTest.main
