import PvsNP.ResolutionClauseSize

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.ClauseSizeTest
open BooleanPolynomial (clauseFalse)
open BooleanPolynomial.Calculus (reduce)
open DecisionSimplify (taut)
open PvsNP.CircuitCNF (constraints WellFormed)

def c : Clause := [⟨0,true⟩,⟨1,false⟩,⟨0,true⟩]
def t : Clause := [⟨0,false⟩,⟨1,true⟩,⟨0,true⟩]

example : (reduce (clauseFalse 2 (c.tail))).length≤(reduce (clauseFalse 2 c)).length := by decide
example : (reduce (clauseFalse 2 c)).length=2 := by decide
example : reduce (clauseFalse 2 t)=[] :=
  taut_clause_reduce_empty (by intro l hl; simp [t] at hl; rcases hl with rfl|rfl|rfl <;> decide) (by decide)

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
    WellFormed 2 gs ∧ gs.length≤1 ∧ w.Earlier (2+gs.length) ∧
    w.Proved ([t]++constraints 2 gs) 2 (reduce (clauseFalse 2 t)) :=
  allocated_taut_input (Nat.le_refl 2)
    (by intro l hl; simp [t] at hl; rcases hl with rfl|rfl|rfl <;> decide) (by decide)

-- A single positive literal changes a one-term negative suffix
-- into a two-term row. Repeated negative literals do not enlarge it.
example : (reduce (clauseFalse 2 [⟨1,false⟩])).length=1 := by decide
example : (reduce (clauseFalse 2 [⟨0,true⟩,⟨1,false⟩])).length=2 := by decide

end PvsNP.CNF.ResolutionProof.ClauseSizeTest

def main : IO Unit := IO.println "Non-tautological suffix and tautological empty-row cases checked; one-gate tautological input theorem instantiated."
