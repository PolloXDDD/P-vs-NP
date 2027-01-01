import PvsNP.ResolutionZeroConcatenation

/-! A reusable interface for a polynomial row already present in
an enlarged chronological resolution database. The zero property
is a covered unit, not an extra semantic or algebraic axiom. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open PvsNP.CircuitCNF (constraints WellFormed)

structure RowWires where
  start : Nat
  plans : List MonomialPlan

def RowWires.output (r : RowWires) : Nat := blockOutput r.start (monomialOutputs r.plans)

def RowWires.Covered (r : RowWires) (db : Formula) (n : Nat) (p : Poly) : Prop :=
  RowAlignment p r.plans ∧ (∀ m∈r.plans,m.Valid db n) ∧
    BlockRows db true r.start (monomialOutputs r.plans)

def RowWires.Proved (r : RowWires) (db : Formula) (n : Nat) (p : Poly) : Prop :=
  r.Covered db n p ∧ WirePin db r.output false

def RowWires.Earlier (r : RowWires) (start : Nat) : Prop :=
  r.output<start ∧ ∀ m∈r.plans,m.output<start

theorem RowWires.Covered.extend {r : RowWires} {db out : Formula} {n : Nat} {p : Poly}
    (h : r.Covered db n p) (inc : ∀ c∈db,c∈out) : r.Covered out n p :=
  ⟨h.1,fun m hm => monomial_valid_extend (h.2.1 m hm) inc,block_rows_extend h.2.2 inc⟩

theorem RowWires.Proved.extend {r : RowWires} {db out : Formula} {n : Nat} {p : Poly}
    (h : r.Proved db n p) (inc : ∀ c∈db,c∈out) : r.Proved out n p :=
  ⟨h.1.extend inc,h.2.extend inc⟩

theorem RowWires.Earlier.mono {r : RowWires} {a b : Nat}
    (h : r.Earlier a) (ab : a≤b) : r.Earlier b :=
  ⟨Nat.lt_of_lt_of_le h.1 ab,fun m hm => Nat.lt_of_lt_of_le (h.2 m hm) ab⟩

def allocatedRow (start : Nat) (p : Poly) : RowWires :=
  ⟨rowSumStart start p,rowPlans start p⟩

theorem allocated_row_output (start : Nat) (p : Poly) :
    (allocatedRow start p).output=rowOutput start p := rfl

theorem allocated_row_covered {db : Formula} {n start : Nat} {p : Poly}
    (fit : BooleanPolynomial.Fits n p)
    (inc : ∀ c∈constraints start (rowGates start p),c∈db) :
    (allocatedRow start p).Covered db n p :=
  ⟨row_alignment start p,row_plans_valid fit inc,row_sum_rows inc⟩

theorem allocated_row_earlier (start : Nat) (p : Poly) :
    (allocatedRow start p).Earlier (start+(rowGates start p).length) := by
  refine ⟨?_,?_⟩
  · rw [allocated_row_output,← row_output_last]
    omega
  · intro m hm
    exact row_plan_output_before_end hm

theorem monomial_outputs_append (xs ys : List MonomialPlan) :
    monomialOutputs (xs++ys)=monomialOutputs xs++monomialOutputs ys := by
  simp [monomialOutputs]

theorem monomial_outputs_length (xs : List MonomialPlan) :
    (monomialOutputs xs).length=xs.length := by simp [monomialOutputs]

end PvsNP.CNF.ResolutionProof
