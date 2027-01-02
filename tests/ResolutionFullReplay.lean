import PvsNP.ResolutionFullReplay

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.FullReplayTest
open BooleanPolynomial (Poly constant clauseFalse)
open BooleanPolynomial.Calculus (reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def c0 : Clause := [⟨0,true⟩]
def c1 : Clause := [⟨0,false⟩]
def f : Formula := [c0,c1]

def src : List BooleanPolynomial.Calculus.Step :=
  [.input 0,.input 1,.multiply 0 ⟨0,false⟩,.multiply 1 ⟨0,true⟩,.add 0 1]

def rows : List Poly :=
  [reduce (clauseFalse 1 c0),reduce (clauseFalse 1 c1),[],[],constant 1 1]

example : BooleanPolynomial.Calculus.replay 1 1 f src []=some rows := by decide
example : BooleanPolynomial.Calculus.next 1 0 f [] (.input 0)=none := by decide
example : BooleanPolynomial.Calculus.next 1 1 f [] (.input 2)=none := by decide
example : BooleanPolynomial.Calculus.next 1 1 f [] (.add 0 0)=none := by decide

theorem bd : BooleanPolynomial.Bounded 1 f := by
  intro c hc l hl
  simp [f] at hc
  rcases hc with rfl|rfl <;> simp [c0,c1] at hl <;> subst l <;> decide

def G := clauseInputGateCost 1 c0+clauseInputGateCost 1 c1
def H := clauseInputProofCost 1 c0+clauseInputProofCost 1 c1

theorem gb : ∀ c∈f,clauseInputGateCost 1 c≤G := by
  intro c hc
  simp [f] at hc
  rcases hc with rfl|rfl <;> unfold G <;> omega

theorem hb : ∀ c∈f,clauseInputProofCost 1 c≤H := by
  intro c hc
  simp [f] at hc
  rcases hc with rfl|rfl <;> unfold H <;> omega

theorem bound : ∀ p∈rows,p.length≤2 := by
  intro p hp
  have h : rows.all (fun p => p.length≤2)=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

-- Actual source replay, both signs and input instructions, from
-- the empty table. No previously proved circuit rows are assumed.
example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out,
    WellFormed 1 gs ∧ gs.length≤fullGateCost 1 2 G*src.length ∧
    run (f++constraints 1 gs) ss=some out ∧
    ss.length≤fullProofCost 1 2 H*src.length+localSteps 6 3+1 ∧ []∈out :=
  full_resolution_refutation (d := 1) bd gb hb (by decide) bound (by simp [rows])

theorem namedInput (n : Nat) (c : Clause) (bd : ∀ l∈c,l.index<n) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
      WellFormed n gs ∧ gs.length≤clauseInputGateCost n c ∧
      w.Earlier (n+gs.length) ∧
      ∃ ss out,run ([c]++constraints n gs) ss=some out ∧
      ss.length≤clauseInputProofCost n c ∧ w.Proved out n (reduce (clauseFalse n c)) :=
  allocated_clause_input (Nat.le_refl n) bd (by simp)

def mixed : Clause := [⟨0,true⟩,⟨2,false⟩,⟨0,true⟩,⟨1,false⟩]
def taut : Clause := [⟨0,true⟩,⟨1,false⟩,⟨0,false⟩]
def negative : Clause := [⟨0,false⟩,⟨1,false⟩,⟨2,false⟩,⟨3,false⟩,⟨4,false⟩]

example := namedInput 3 mixed (by intro l hl; simp [mixed] at hl; rcases hl with rfl|rfl|rfl|rfl <;> decide)
example := namedInput 2 taut (by intro l hl; simp [taut] at hl; rcases hl with rfl|rfl|rfl <;> decide)
example := namedInput 5 negative (by intro l hl; simp [negative] at hl; rcases hl with rfl|rfl|rfl|rfl|rfl <;> decide)
example := namedInput 0 [] (by simp)
example : reduce (clauseFalse 2 taut)=[] := by decide

end PvsNP.CNF.ResolutionProof.FullReplayTest

def main : IO Unit := IO.println "Five accepted chronological instructions (two input, both multiplier signs, addition) yield constant one; full refutation and four additional clause shapes kernel-checked. Invalid source references and degree rejected."
