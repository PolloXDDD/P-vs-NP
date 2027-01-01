import PvsNP.ResolutionAllocatedGates

/-! Composable local wire relations on one numbered clause database.
Each new relation is witnessed by covered clauses obtained through
a genuine resolution run. Aliased operands need no tautology axioms. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (gateFormula constraints)

theorem rename_append (r : Nat→Nat) (f g : Formula) :
    rename r (f++g)=rename r f++rename r g := by simp [rename]

theorem rename_wire_equal (r : Nat→Nat) (i j : Nat) :
    rename r (wireEqual i j)=wireEqual (r i) (r j) := rfl

theorem rename_wire_unit (r : Nat→Nat) (i : Nat) (b : Bool) :
    rename r [wireUnit i b]=[wireUnit (r i) b] := rfl

theorem live_equal_exact (i j : Nat) :
    livePremises (wireEqual i j)=aliasEqual i j := by
  by_cases h : i=j
  · subst j
    simp [livePremises,wireEqual,wireClause,aliasEqual,DecisionSimplify.taut,VariableElimination.has]
  · have ne : j≠i := Ne.symm h
    simp [livePremises,wireEqual,wireClause,aliasEqual,DecisionSimplify.taut,VariableElimination.has,h,ne]

theorem live_unit_exact (i : Nat) (b : Bool) :
    livePremises [wireUnit i b]=[wireUnit i b] := by
  cases b <;> simp [livePremises,wireUnit,DecisionSimplify.taut,VariableElimination.has]

theorem covered_append {f g db : Formula} :
    Covered (f++g) db ↔ Covered f db ∧ Covered g db := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨p,q⟩ c hc
    exact (List.mem_append.mp hc).elim (p c) (q c)

theorem live_append {f g db : Formula} :
    LiveCovered (f++g) db ↔ LiveCovered f db ∧ LiveCovered g db := by
  unfold LiveCovered livePremises
  rw [List.filter_append,covered_append]

def WireEq (db : Formula) (i j : Nat) : Prop := Covered (aliasEqual i j) db

def WirePin (db : Formula) (i : Nat) (b : Bool) : Prop := Covered [wireUnit i b] db

def GateRows (db : Formula) (z : Nat) (g : PvsNP.CircuitCNF.Gate) : Prop :=
  LiveCovered (gateFormula z g) db

theorem eq_refl (db : Formula) (i : Nat) : WireEq db i i := by
  simp [WireEq,aliasEqual,Covered]

theorem eq_symm {db : Formula} {u v : Nat} (h : WireEq db u v) : WireEq db v u := by
  by_cases e : u=v
  · subst v
    exact eq_refl _ _
  · unfold WireEq aliasEqual at h ⊢
    rw [ite_eq_right e] at h
    rw [ite_eq_right (Ne.symm e)]
    intro c hc
    simp [wireEqual] at hc
    rcases hc with rfl|rfl
    · obtain ⟨p,pm,sub⟩ := h (wireClause u v false) (by simp [wireEqual])
      refine ⟨p,pm,subclause_trans sub ?_⟩
      intro l hl
      simp [wireClause] at hl ⊢
      exact hl.elim Or.inr Or.inl
    · obtain ⟨p,pm,sub⟩ := h (wireClause u v true) (by simp [wireEqual])
      refine ⟨p,pm,subclause_trans sub ?_⟩
      intro l hl
      simp [wireClause] at hl ⊢
      exact hl.elim Or.inr Or.inl

theorem WireEq.extend {db out : Formula} {i j : Nat} (h : WireEq db i j)
    (inc : ∀ c∈db,c∈out) : WireEq out i j := covered_mono h inc

theorem WirePin.extend {db out : Formula} {i : Nat} {b : Bool} (h : WirePin db i b)
    (inc : ∀ c∈db,c∈out) : WirePin out i b := covered_mono h inc

theorem GateRows.extend {db out : Formula} {z : Nat} {g : PvsNP.CircuitCNF.Gate}
    (h : GateRows db z g) (inc : ∀ c∈db,c∈out) : GateRows out z g := live_covered_mono h inc

theorem actual_gate_rows {db : Formula} {n j : Nat} {gs : List PvsNP.CircuitCNF.Gate}
    {g : PvsNP.CircuitCNF.Gate} (ref : gs[j]?=some g)
    (contains : ∀ c∈constraints n gs,c∈db) : GateRows db (n+j) g := by
  intro c hc
  exact ⟨c,contains c (gate_formula_in_constraints ref c (List.mem_filter.mp hc).1),fun _ h => h⟩

theorem eq_live {db : Formula} {i j : Nat} (h : WireEq db i j) :
    LiveCovered (wireEqual i j) db := by
  unfold LiveCovered
  rwa [live_equal_exact]

theorem pin_live {db : Formula} {i : Nat} {b : Bool} (h : WirePin db i b) :
    LiveCovered [wireUnit i b] db := by
  unfold LiveCovered
  rwa [live_unit_exact]

def binaryRuleCost : Nat := 2*localSteps 12 6

def localMap (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- Apply congruence to two actually covered gate definitions and two
previously derived operand equalities. The cost is a fixed constant. -/
theorem compose_binary {db : Formula} {a b c d u v : Nat} (op : Bool→Bool→Bool)
    (left : GateRows db u (.binary a b op)) (right : GateRows db v (.binary c d op))
    (sameA : WireEq db a c) (sameB : WireEq db b d) :
    ∃ ss out,run db ss=some out ∧ ss.length≤binaryRuleCost ∧ WireEq out u v := by
  let r := localMap [a,b,c,d,u,v]
  have cov : LiveCovered (rename r (binaryCongruence op)) db := by
    change LiveCovered (gateFormula u (.binary a b op)++gateFormula v (.binary c d op)++
      wireEqual a c++wireEqual b d) db
    exact live_append.mpr ⟨live_append.mpr ⟨live_append.mpr ⟨left,right⟩,eq_live sameA⟩,eq_live sameB⟩
  exact live_binary_congruence op cov

theorem compose_trans {db : Formula} {a b c : Nat}
    (ab : WireEq db a b) (bc : WireEq db b c) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps 4 3 ∧ WireEq out a c := by
  let r := localMap [a,b,c]
  have cov : LiveCovered (rename r equalityTransPremises) db := by
    change LiveCovered (wireEqual a b++wireEqual b c) db
    exact live_append.mpr ⟨eq_live ab,eq_live bc⟩
  exact live_equality_trans cov

theorem compose_pin {db : Formula} {a b : Nat} {v : Bool}
    (eq : WireEq db a b) (pin : WirePin db a v) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 3 2 ∧ WirePin out b v := by
  let r := localMap [a,b]
  have cov : LiveCovered (rename r (equalityUnitPremises v)) db := by
    change LiveCovered (wireEqual a b++[wireUnit a v]) db
    exact live_append.mpr ⟨eq_live eq,pin_live pin⟩
  exact live_equality_unit v cov

theorem constant_pin {db : Formula} {z : Nat} {b : Bool} (g : GateRows db z (.constant b)) :
    WirePin db z b := by
  unfold GateRows at g
  change LiveCovered [wireUnit z b] db at g
  unfold LiveCovered at g
  rw [live_unit_exact] at g
  exact g

def pinPairPremises (b : Bool) : Formula := [wireUnit 0 b,wireUnit 1 b]

theorem pin_pair_entails (b : Bool) (a : Nat→Bool) (h : Residual.satisfies a (pinPairPremises b)) :
    a 0=a 1 := by
  exact ((wire_unit_model a 0 b).mp (h _ (by simp [pinPairPremises]))).trans
    ((wire_unit_model a 1 b).mp (h _ (by simp [pinPairPremises]))).symm

theorem compose_equal_pins {db : Formula} {a b : Nat} {v : Bool}
    (p : WirePin db a v) (q : WirePin db b v) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps 2 2 ∧ WireEq out a b := by
  let r := localMap [a,b]
  have cov : LiveCovered (rename r (pinPairPremises v)) db := by
    change LiveCovered ([wireUnit a v]++[wireUnit b v]) db
    exact live_append.mpr ⟨pin_live p,pin_live q⟩
  apply live_alias_equality _ _ cov (pin_pair_entails v)
  · intro c hc l hl
    simp [pinPairPremises,wireUnit] at hc
    rcases hc with rfl|rfl <;> simp at hl <;> subst l <;> simp
  · simp [pinPairPremises]

theorem compose_xor_zero {db : Formula} {a b z : Nat}
    (g : GateRows db z (xorGate a b)) (p : WirePin db a false) (q : WirePin db b false) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 6 3 ∧ WirePin out z false := by
  let r := localMap [a,b,z]
  have cov : LiveCovered (rename r xorZeroPremises) db := by
    change LiveCovered (gateFormula z (xorGate a b)++([wireUnit a false]++[wireUnit b false])) db
    exact live_append.mpr ⟨g,live_append.mpr ⟨pin_live p,pin_live q⟩⟩
  apply live_alias_unit _ _ cov xor_zero_entails
  · intro c hc l hl
    simp [xorZeroPremises,constraints,xorGate,gateFormula,wireUnit] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl|rfl <;> decide
  · decide

theorem compose_and_zero {db : Formula} {a b z : Nat}
    (g : GateRows db z (andGate a b)) (p : WirePin db a false) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 5 3 ∧ WirePin out z false := by
  let r := localMap [a,b,z]
  have cov : LiveCovered (rename r andZeroPremises) db := by
    change LiveCovered (gateFormula z (andGate a b)++[wireUnit a false]) db
    exact live_append.mpr ⟨g,pin_live p⟩
  apply live_alias_unit _ _ cov and_zero_entails
  · intro c hc l hl
    simp [andZeroPremises,constraints,andGate,gateFormula,wireUnit] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl|rfl <;> decide
  · decide

def unaryCongruence (op : Bool→Bool) : Formula :=
  constraints 2 [.unary 0 op,.unary 1 op]++wireEqual 0 1

theorem unary_congruence_bounded (op : Bool→Bool) :
    BooleanPolynomial.Bounded 4 (unaryCongruence op) := by
  intro c hc l hl
  simp [unaryCongruence,constraints,gateFormula,wireEqual,wireClause] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl <;> simp

theorem unary_congruence_entails (op : Bool→Bool) (a : Nat→Bool)
    (h : Residual.satisfies a (unaryCongruence op)) : a 2=a 3 := by
  obtain ⟨g,e⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have eq := (wire_equal_model a 0 1).mp e
  have model : PvsNP.CircuitCNF.Model a
      (gateFormula 2 (.unary 0 op)++gateFormula 3 (.unary 1 op)) := by
    simpa [constraints] using g
  obtain ⟨p,q⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp model
  have pa := (PvsNP.CircuitCNF.gate_correct a 2 (.unary 0 op)).mp p
  have qa := (PvsNP.CircuitCNF.gate_correct a 3 (.unary 1 op)).mp q
  simp [PvsNP.CircuitCNF.Gate.eval] at pa qa
  rw [pa,qa,eq]

theorem compose_unary {db : Formula} {a b u v : Nat} (op : Bool→Bool)
    (left : GateRows db u (.unary a op)) (right : GateRows db v (.unary b op))
    (eq : WireEq db a b) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps 6 4 ∧ WireEq out u v := by
  let r := localMap [a,b,u,v]
  have cov : LiveCovered (rename r (unaryCongruence op)) db := by
    change LiveCovered (gateFormula u (.unary a op)++gateFormula v (.unary b op)++wireEqual a b) db
    exact live_append.mpr ⟨live_append.mpr ⟨left,right⟩,eq_live eq⟩
  exact live_alias_equality (unary_congruence_bounded op)
    (by simp [unaryCongruence,constraints,gateFormula,wireEqual]) cov (unary_congruence_entails op)

theorem identity_gate_eq {db : Formula} {i z : Nat}
    (g : GateRows db z (.unary i id)) : WireEq db i z := by
  by_cases e : i=z
  · subst z
    exact eq_refl _ _
  · have h : LiveCovered (wireEqual i z) db := by
      intro c hc
      have mem := (List.mem_filter.mp hc).1
      simp [wireEqual,wireClause] at mem
      have old : c∈gateFormula z (.unary i id) := by
        rcases mem with rfl|rfl <;> simp [gateFormula]
      exact g c (List.mem_filter.mpr ⟨old,(List.mem_filter.mp hc).2⟩)
    unfold LiveCovered at h
    rw [live_equal_exact] at h
    exact h

end PvsNP.CNF.ResolutionProof
