import PvsNP.ResolutionClauseInput

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.ClauseInputTest
open PvsNP.CircuitCNF (constraints WellFormed)
open BooleanPolynomial.Calculus.Closure (clauseGates clauseWire)

def baseDB (n : Nat) (c : Clause) : Formula := [c]++constraints n (clauseGates n c)

theorem checkNamed (n : Nat) (c : Clause) (bd : ∀ l∈c,l.index<n) :
    WellFormed n (clauseGates n c) ∧
    ∃ ss out,run (baseDB n c) ss=some out ∧ ss.length≤5*c.length ∧
      WirePin out (clauseWire n c) false :=
  ⟨BooleanPolynomial.Calculus.Closure.clause_gates_wf bd,
    clause_falsity_zero bd (singleton_covered (by simp [baseDB]))
      (fun p hp => List.mem_append_right _ hp)⟩

def positive : Clause := [⟨0,true⟩]
def negative : Clause := [⟨0,false⟩,⟨1,false⟩,⟨2,false⟩,⟨3,false⟩,⟨4,false⟩]
def repeats : Clause := [⟨0,true⟩,⟨2,false⟩,⟨0,true⟩,⟨1,false⟩]
def tautology : Clause := [⟨0,true⟩,⟨1,false⟩,⟨0,false⟩,⟨1,false⟩]

example := checkNamed 1 positive (by intro l hl; simp [positive] at hl; subst l; decide)
example := checkNamed 5 negative (by intro l hl; simp [negative] at hl; rcases hl with rfl|rfl|rfl|rfl|rfl <;> decide)
example := checkNamed 3 repeats (by intro l hl; simp [repeats] at hl; rcases hl with rfl|rfl|rfl|rfl <;> decide)
example := checkNamed 2 tautology (by intro l hl; simp [tautology] at hl; rcases hl with rfl|rfl|rfl|rfl <;> decide)
example := checkNamed 0 [] (by simp)

-- Explicit numbered proof for a one-literal clause. The third
-- resolution derives a covered implication from the actual unary
-- and conjunction truth tables; the fourth consumes the input.
def trace : List Step := [⟨2,4,5⟩,⟨1,4,6⟩,⟨2,9,3⟩,⟨0,0,10⟩]

example : (run (baseDB 1 positive) trace).map (fun db => db[11]?) =
    some (some [⟨3,false⟩,⟨3,false⟩]) := by decide

example : (run (baseDB 1 positive) [⟨2,4,8⟩])=none := by decide

def circuitOK (n : Nat) (c : Clause) : Bool :=
  (ParityProjection.words n).all fun bits =>
    let a := ParityProjection.value bits
    let v := PvsNP.CircuitCNF.run n a (clauseGates n c)
    v (clauseWire n c) == !BooleanPolynomial.clauseSat bits c

example : circuitOK 1 positive=true := by decide
example : circuitOK 5 negative=true := by decide
example : circuitOK 3 repeats=true := by decide
example : circuitOK 2 tautology=true := by decide
example : circuitOK 0 []=true := by decide

def main : IO Unit := do
  IO.println "Clause-falsity circuits: 47 assignments; five kernel-checked input shapes; explicit four-step proof and invalid reference checked."

end PvsNP.CNF.ResolutionProof.ClauseInputTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.ClauseInputTest.main
