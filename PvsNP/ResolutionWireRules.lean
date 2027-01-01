import PvsNP.ResolutionWireGadgets

/-! Local congruence and propagation for proof composition. Each rule
is derived from a finite truth-table CNF and the already established
unit/equality clauses. Covered premises permit stronger subclauses
without introducing a weakening rule. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints)
open VariableElimination (holds)

def wireEqual (i j : Nat) : Formula := [wireClause i j true,wireClause i j false]
def wireUnit (i : Nat) (b : Bool) : Clause := [⟨i,b⟩]

theorem wire_equal_model (a : Nat→Bool) (i j : Nat) :
    Residual.satisfies a (wireEqual i j) ↔ a i=a j := by
  change (∀ c∈wireEqual i j,holds a c) ↔ _
  cases hi : a i <;> cases hj : a j <;> simp [wireEqual,wireClause,holds,hi,hj]

theorem wire_unit_model (a : Nat→Bool) (i : Nat) (b : Bool) :
    holds a (wireUnit i b) ↔ a i=b := by simp [wireUnit,holds]

theorem unit_target_falsifiable (i : Nat) (b : Bool) :
    ∃ a : Nat→Bool,∀ l∈wireUnit i b,a l.index≠l.positive := by
  refine ⟨fun _ => !b,?_⟩
  intro l hl
  simp [wireUnit] at hl
  subst l
  cases b <;> simp

theorem unit_covered {k C i : Nat} {r : Nat→Nat} {f db : Formula} {b : Bool}
    (inj : InjectiveBelow k r) (bd : BooleanPolynomial.Bounded k f) (cnt : f.length≤C)
    (covered : Covered (rename r f) db)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → a i=b) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps C k ∧ Covered [wireUnit (r i) b] out := by
  obtain ⟨ss,out,c,ok,mem,sub,bound⟩ := embed_covered_consequence inj bd cnt covered
    (fun a h => (wire_unit_model a i b).mpr (entails a h)) (unit_target_falsifiable i b)
  refine ⟨ss,out,ok,bound,?_⟩
  intro q hq
  simp at hq
  subst q
  exact ⟨c,mem,by simpa [wireUnit,renameLit] using sub⟩

def binaryCongruence (op : Bool→Bool→Bool) : Formula :=
  constraints 4 [.binary 0 1 op,.binary 2 3 op]++wireEqual 0 2++wireEqual 1 3

theorem binary_congruence_bounded (op : Bool→Bool→Bool) :
    BooleanPolynomial.Bounded 6 (binaryCongruence op) := by
  intro c hc l hl
  simp [binaryCongruence,constraints,PvsNP.CircuitCNF.gateFormula,wireEqual,wireClause] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl|rfl <;> simp

theorem binary_congruence_count (op : Bool→Bool→Bool) :
    (binaryCongruence op).length≤12 := by
  simp [binaryCongruence,constraints,PvsNP.CircuitCNF.gateFormula,wireEqual]

theorem binary_congruence_entails (op : Bool→Bool→Bool) (a : Nat→Bool)
    (h : Residual.satisfies a (binaryCongruence op)) : a 4=a 5 := by
  obtain ⟨p,q⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  obtain ⟨g,e⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp p
  have left := (wire_equal_model a 0 2).mp e
  have right := (wire_equal_model a 1 3).mp q
  have model : PvsNP.CircuitCNF.Model a
      (PvsNP.CircuitCNF.gateFormula 4 (.binary 0 1 op)++PvsNP.CircuitCNF.gateFormula 5 (.binary 2 3 op)) := by
    simpa [constraints] using g
  obtain ⟨g4,g5⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp model
  have a4 := (PvsNP.CircuitCNF.gate_correct a 4 (.binary 0 1 op)).mp g4
  have a5 := (PvsNP.CircuitCNF.gate_correct a 5 (.binary 2 3 op)).mp g5
  simp [PvsNP.CircuitCNF.Gate.eval] at a4 a5
  rw [a4,a5,left,right]

theorem binary_congruence_proof (op : Bool→Bool→Bool) {r : Nat→Nat} {db : Formula}
    (inj : InjectiveBelow 6 r) (cov : Covered (rename r (binaryCongruence op)) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps 12 6 ∧
      Covered (wireEqual (r 4) (r 5)) out :=
  equality_covered inj (binary_congruence_bounded op) (binary_congruence_count op) cov
    (by decide) (binary_congruence_entails op)

def xorZeroPremises : Formula := constraints 2 [xorGate 0 1]++[wireUnit 0 false,wireUnit 1 false]
def andZeroPremises : Formula := constraints 2 [andGate 0 1]++[wireUnit 0 false]
def complementProduct : Formula := constraints 1 [notGate 0,andGate 0 1]

theorem xor_zero_entails (a : Nat→Bool) (h : Residual.satisfies a xorZeroPremises) : a 2=false := by
  obtain ⟨g,u⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have h0 := (wire_unit_model a 0 false).mp (u _ (by simp))
  have h1 := (wire_unit_model a 1 false).mp (u _ (by simp))
  have e := (PvsNP.CircuitCNF.gate_correct a 2 (xorGate 0 1)).mp (by simpa [constraints] using g)
  simpa [xorGate,PvsNP.CircuitCNF.Gate.eval,h0,h1] using e

theorem and_zero_entails (a : Nat→Bool) (h : Residual.satisfies a andZeroPremises) : a 2=false := by
  obtain ⟨g,u⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have h0 := (wire_unit_model a 0 false).mp (u _ (by simp))
  have e := (PvsNP.CircuitCNF.gate_correct a 2 (andGate 0 1)).mp (by simpa [constraints] using g)
  simpa [andGate,PvsNP.CircuitCNF.Gate.eval,h0] using e

theorem complement_product_entails (a : Nat→Bool) (h : Residual.satisfies a complementProduct) : a 2=false := by
  have fix := PvsNP.CircuitCNF.model_run 1 a [notGate 0,andGate 0 1] h
  have e : PvsNP.CircuitCNF.run 1 a [notGate 0,andGate 0 1] 2=false := by
    simp [PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,notGate,andGate,PvsNP.CircuitCNF.Gate.eval]
    <;> cases a 0 <;> rfl
  rw [fix] at e
  exact e

theorem xor_zero_proof {r : Nat→Nat} {db : Formula}
    (inj : InjectiveBelow 3 r) (cov : Covered (rename r xorZeroPremises) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 6 3 ∧ Covered [wireUnit (r 2) false] out := by
  apply unit_covered inj _ _ cov xor_zero_entails
  · intro c hc l hl
    simp [xorZeroPremises,constraints,xorGate,PvsNP.CircuitCNF.gateFormula,wireUnit] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl|rfl <;> simp
  · decide

theorem and_zero_proof {r : Nat→Nat} {db : Formula}
    (inj : InjectiveBelow 3 r) (cov : Covered (rename r andZeroPremises) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 5 3 ∧ Covered [wireUnit (r 2) false] out := by
  apply unit_covered inj _ _ cov and_zero_entails
  · intro c hc l hl
    simp [andZeroPremises,constraints,andGate,PvsNP.CircuitCNF.gateFormula,wireUnit] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl|rfl <;> simp
  · decide

theorem complement_product_proof {r : Nat→Nat} {db : Formula}
    (inj : InjectiveBelow 3 r) (cov : Covered (rename r complementProduct) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 6 3 ∧ Covered [wireUnit (r 2) false] out := by
  apply unit_covered inj _ _ cov complement_product_entails
  · exact BooleanPolynomial.Calculus.Closure.constraints_bounded
      (show PvsNP.CircuitCNF.WellFormed 1 [notGate 0,andGate 0 1] from ⟨by simp [notGate,PvsNP.CircuitCNF.Gate.valid],⟨⟨by decide,by decide⟩,trivial⟩⟩)
      (by decide)
  · decide

end PvsNP.CNF.ResolutionProof
