import PvsNP.ResolutionLivePremises

/-! Connect a local gadget's renamed clauses to actual gate declarations
of an ordered ambient extension. Gate indices may be aliased; output
indices are checked against the actual allocated declarations. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints gateFormula)

def renameGate (r : Nat→Nat) : PvsNP.CircuitCNF.Gate → PvsNP.CircuitCNF.Gate
  | .constant b => .constant b
  | .unary i f => .unary (r i) f
  | .binary i j f => .binary (r i) (r j) f

theorem rename_gate_formula (r : Nat→Nat) (i : Nat) (g : PvsNP.CircuitCNF.Gate) :
    rename r (gateFormula i g)=gateFormula (r i) (renameGate r g) := by
  cases g <;> rfl

theorem gate_formula_in_constraints {n : Nat} {gs : List PvsNP.CircuitCNF.Gate}
    {j : Nat} {g : PvsNP.CircuitCNF.Gate} (h : gs[j]?=some g) :
    ∀ c∈gateFormula (n+j) g,c∈constraints n gs := by
  induction gs generalizing n j with
  | nil => simp at h
  | cons q qs ih =>
    cases j with
    | zero =>
      simp at h
      subst g
      intro c hc
      exact List.mem_append_left _ hc
    | succ j =>
      have tail : qs[j]?=some g := by simpa using h
      intro c hc
      apply List.mem_append_right
      apply ih (n := n+1) tail
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using hc

/-- Handle nonconsecutive ambient allocation by requiring each
local gate to occur at the mapped output coordinate. No equality of
functions is guessed: a successful membership proof identifies the
actual gate table and its actual mapped input references. -/
def Allocated (r : Nat→Nat) (localStart globalStart : Nat)
    (src dst : List PvsNP.CircuitCNF.Gate) : Prop :=
  ∀ i g,src[i]?=some g → ∃ j,r (localStart+i)=globalStart+j ∧
    dst[j]?=some (renameGate r g)

theorem allocated_constraints_subset {r : Nat→Nat} {l n : Nat}
    {gs hs : List PvsNP.CircuitCNF.Gate} (alloc : Allocated r l n gs hs) :
    ∀ c∈rename r (constraints l gs),c∈constraints n hs := by
  induction gs generalizing l with
  | nil => simp [constraints,rename]
  | cons g gs ih =>
    intro c hc
    have parts : c∈rename r (gateFormula l g) ∨ c∈rename r (constraints (l+1) gs) := by
      simpa [constraints,rename,List.map_append] using hc
    rcases parts with h|h
    · obtain ⟨j,e,ref⟩ := alloc 0 g rfl
      rw [rename_gate_formula] at h
      simp only [Nat.add_zero] at e
      rw [e] at h
      exact gate_formula_in_constraints ref c h
    · have tail : Allocated r (l+1) n gs hs := by
        intro i q ref
        obtain ⟨j,e,ok⟩ := alloc (i+1) q (by simpa using ref)
        exact ⟨j,by simpa [Nat.add_assoc,Nat.add_comm 1 i] using e,ok⟩
      exact ih tail c h

theorem allocated_live_covered {r : Nat→Nat} {l n : Nat}
    {gs hs : List PvsNP.CircuitCNF.Gate} {db : Formula}
    (alloc : Allocated r l n gs hs)
    (contains : ∀ c∈constraints n hs,c∈db) :
    LiveCovered (rename r (constraints l gs)) db := by
  intro c hc
  have mem := contains c (allocated_constraints_subset alloc c (List.mem_filter.mp hc).1)
  exact ⟨c,mem,fun _ h => h⟩

/-- The gadget theorem now consumes actual ambient gate declarations
rather than a separate collection of postulated equivalent rows. -/
theorem actual_gadget_proof {g : WireGadget} {r : Nat→Nat} {n : Nat}
    {hs : List PvsNP.CircuitCNF.Gate} {db : Formula}
    (member : g∈gadgets) (alloc : Allocated r g.inputs n g.gates hs)
    (contains : ∀ c∈constraints n hs,c∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps (4*g.gates.length) g.width ∧
      Covered (aliasEqual (r g.lhs) (r g.rhs)) out :=
  live_gadget member (allocated_live_covered alloc contains)

theorem gadget_fixed_resources {g : WireGadget} (h : g∈gadgets) :
    g.width≤9 ∧ 4*g.gates.length≤24 := by
  simp [gadgets] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- A single constant works for the nine gadgets at any placement,
regardless of the ambient formula size or numerical wire names. -/
theorem actual_gadget_uniform {g : WireGadget} {r : Nat→Nat} {n : Nat}
    {hs : List PvsNP.CircuitCNF.Gate} {db : Formula}
    (h : g∈gadgets) (alloc : Allocated r g.inputs n g.gates hs)
    (contains : ∀ c∈constraints n hs,c∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps 24 9 ∧
      Covered (aliasEqual (r g.lhs) (r g.rhs)) out := by
  obtain ⟨ss,out,ok,bound,cov⟩ := actual_gadget_proof h alloc contains
  obtain ⟨w,c⟩ := gadget_fixed_resources h
  have b := Nat.le_trans (steps_capacity_mono c g.width) (steps_mono 24 w)
  exact ⟨ss,out,ok,Nat.le_trans bound (Nat.mul_le_mul_left 2 b),cov⟩

end PvsNP.CNF.ResolutionProof
