import PvsNP.ResolutionAccumulatorChains

/-! Adjacent exchanges and duplicate elimination in named accumulator
chains. Both sides may have independent prefix wires and actual
independent gate outputs. Local relations are transported along the
remaining suffix using the linear congruence theorem. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints gateFormula)

def swapPremises (op : Bool→Bool→Bool) : Formula :=
  constraints 4 [.binary 0 2 op,.binary 4 3 op,.binary 1 3 op,.binary 6 2 op]++wireEqual 0 1

def Exchange (op : Bool→Bool→Bool) : Prop :=
  ∀ a b c : Bool,op (op a b) c=op (op a c) b

theorem xor_exchange : Exchange Bool.xor := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

theorem and_exchange : Exchange (· && ·) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

theorem swap_bounded (op : Bool→Bool→Bool) :
    BooleanPolynomial.Bounded 8 (swapPremises op) := by
  intro c hc l hl
  simp [swapPremises,constraints,gateFormula,wireEqual,wireClause] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl|rfl <;> simp

theorem swap_count (op : Bool→Bool→Bool) : (swapPremises op).length≤18 := by
  simp [swapPremises,constraints,gateFormula,wireEqual]

theorem swap_entails {op : Bool→Bool→Bool} (law : Exchange op) (a : Nat→Bool)
    (h : Residual.satisfies a (swapPremises op)) : a 5=a 7 := by
  obtain ⟨g,e⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have eq := (wire_equal_model a 0 1).mp e
  have fixed := PvsNP.CircuitCNF.model_run 4 a
    [.binary 0 2 op,.binary 4 3 op,.binary 1 3 op,.binary 6 2 op] g
  have same : PvsNP.CircuitCNF.run 4 a
      [.binary 0 2 op,.binary 4 3 op,.binary 1 3 op,.binary 6 2 op] 5=
      PvsNP.CircuitCNF.run 4 a
      [.binary 0 2 op,.binary 4 3 op,.binary 1 3 op,.binary 6 2 op] 7 := by
    simp [PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,PvsNP.CircuitCNF.Gate.eval]
    rw [eq]
    exact law _ _ _
  rw [fixed] at same
  exact same

def exchangeCost : Nat := 2*localSteps 18 8

theorem compose_exchange {db : Formula} {op : Bool→Bool→Bool}
    {a b x y u z v w : Nat} (law : Exchange op)
    (preEq : WireEq db a b)
    (l1 : GateRows db u (.binary a x op)) (l2 : GateRows db z (.binary u y op))
    (r1 : GateRows db v (.binary b y op)) (r2 : GateRows db w (.binary v x op)) :
    ∃ ss out,run db ss=some out ∧ ss.length≤exchangeCost ∧ WireEq out z w := by
  let r := localMap [a,b,x,y,u,z,v,w]
  have cov : LiveCovered (rename r (swapPremises op)) db := by
    change LiveCovered ((gateFormula u (.binary a x op)++(gateFormula z (.binary u y op)++
      (gateFormula v (.binary b y op)++gateFormula w (.binary v x op))))++wireEqual a b) db
    exact live_append.mpr ⟨live_append.mpr ⟨l1,live_append.mpr ⟨l2,live_append.mpr ⟨r1,r2⟩⟩⟩,eq_live preEq⟩
  exact live_alias_equality (swap_bounded op) (swap_count op) cov (swap_entails law)

def cancelPremises : Formula :=
  constraints 3 [xorGate 0 2,xorGate 3 2]++wireEqual 0 1

theorem cancel_bounded : BooleanPolynomial.Bounded 5 cancelPremises := by
  intro c hc l hl
  simp [cancelPremises,constraints,xorGate,gateFormula,wireEqual,wireClause] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl|rfl <;> decide

theorem cancel_entails (a : Nat→Bool) (h : Residual.satisfies a cancelPremises) : a 4=a 1 := by
  obtain ⟨g,e⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have eq := (wire_equal_model a 0 1).mp e
  have fixed := PvsNP.CircuitCNF.model_run 3 a [xorGate 0 2,xorGate 3 2] g
  have same : PvsNP.CircuitCNF.run 3 a [xorGate 0 2,xorGate 3 2] 4=a 1 := by
    simp [PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,xorGate,PvsNP.CircuitCNF.Gate.eval,eq]
  rw [fixed] at same
  exact same

def cancelCost : Nat := 2*localSteps 10 5

theorem compose_cancel {db : Formula} {a b x u z : Nat}
    (preEq : WireEq db a b) (l1 : GateRows db u (xorGate a x)) (l2 : GateRows db z (xorGate u x)) :
    ∃ ss out,run db ss=some out ∧ ss.length≤cancelCost ∧ WireEq out z b := by
  let r := localMap [a,b,x,u,z]
  have cov : LiveCovered (rename r cancelPremises) db := by
    change LiveCovered ((gateFormula u (xorGate a x)++gateFormula z (xorGate u x))++wireEqual a b) db
    exact live_append.mpr ⟨live_append.mpr ⟨l1,l2⟩,eq_live preEq⟩
  exact live_alias_equality cancel_bounded (by decide : cancelPremises.length≤10) cov cancel_entails

def duplicatePremises : Formula :=
  constraints 3 [andGate 0 2,andGate 3 2,andGate 1 2]++wireEqual 0 1

theorem duplicate_bounded : BooleanPolynomial.Bounded 6 duplicatePremises := by
  intro c hc l hl
  simp [duplicatePremises,constraints,andGate,gateFormula,wireEqual,wireClause] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl|rfl <;> decide

theorem duplicate_entails (a : Nat→Bool) (h : Residual.satisfies a duplicatePremises) : a 4=a 5 := by
  obtain ⟨g,e⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have eq := (wire_equal_model a 0 1).mp e
  have fixed := PvsNP.CircuitCNF.model_run 3 a [andGate 0 2,andGate 3 2,andGate 1 2] g
  have same : PvsNP.CircuitCNF.run 3 a [andGate 0 2,andGate 3 2,andGate 1 2] 4=
      PvsNP.CircuitCNF.run 3 a [andGate 0 2,andGate 3 2,andGate 1 2] 5 := by
    simp [PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,andGate,PvsNP.CircuitCNF.Gate.eval,eq]
  rw [fixed] at same
  exact same

def duplicateCost : Nat := 2*localSteps 14 6

theorem compose_duplicate {db : Formula} {a b x u z w : Nat}
    (preEq : WireEq db a b) (l1 : GateRows db u (andGate a x))
    (l2 : GateRows db z (andGate u x)) (r1 : GateRows db w (andGate b x)) :
    ∃ ss out,run db ss=some out ∧ ss.length≤duplicateCost ∧ WireEq out z w := by
  let r := localMap [a,b,x,u,z,w]
  have cov : LiveCovered (rename r duplicatePremises) db := by
    change LiveCovered ((gateFormula u (andGate a x)++(gateFormula z (andGate u x)++
      gateFormula w (andGate b x)))++wireEqual a b) db
    exact live_append.mpr ⟨live_append.mpr ⟨l1,live_append.mpr ⟨l2,r1⟩⟩,eq_live preEq⟩
  exact live_alias_equality duplicate_bounded (by decide : duplicatePremises.length≤14) cov duplicate_entails

/-- Compose a bounded local rewrite with a common suffix. The
suffix length is charged explicitly in the resulting proof. -/
theorem rewrite_then_tail {db : Formula} {op : Bool→Bool→Bool} {a b L : Nat} {xs ys : Chain}
    (first : ∃ ss out,run db ss=some out ∧ ss.length≤L ∧ WireEq out a b)
    (left : ChainRows db op a xs) (right : ChainRows db op b ys)
    (pairs : ChainFactorsEq db xs ys) :
    ∃ ss out,run db ss=some out ∧ ss.length≤L+binaryRuleCost*xs.length ∧
      WireEq out (chainEnd a xs) (chainEnd b ys) := by
  obtain ⟨ps,next,ok,len,eq⟩ := first
  have inc := run_subset ok
  obtain ⟨qs,out,rest,cost,final⟩ := chain_congruence (chain_rows_extend left inc)
      (chain_rows_extend right inc) eq (chain_factors_extend pairs inc)
  refine ⟨ps++qs,out,?_,?_,final⟩
  · rw [run_append,ok]
    exact rest
  · simp only [List.length_append]
    omega

theorem exchange_then_tail {db : Formula} {op : Bool→Bool→Bool}
    {a b x y u z v w : Nat} {xs ys : Chain} (law : Exchange op)
    (preEq : WireEq db a b)
    (l1 : GateRows db u (.binary a x op)) (l2 : GateRows db z (.binary u y op))
    (r1 : GateRows db v (.binary b y op)) (r2 : GateRows db w (.binary v x op))
    (left : ChainRows db op z xs) (right : ChainRows db op w ys)
    (pairs : ChainFactorsEq db xs ys) :
    ∃ ss out,run db ss=some out ∧ ss.length≤exchangeCost+binaryRuleCost*xs.length ∧
      WireEq out (chainEnd z xs) (chainEnd w ys) :=
  rewrite_then_tail (compose_exchange law preEq l1 l2 r1 r2) left right pairs

theorem cancel_then_tail {db : Formula} {a b x u z : Nat} {xs ys : Chain}
    (preEq : WireEq db a b) (l1 : GateRows db u (xorGate a x)) (l2 : GateRows db z (xorGate u x))
    (left : ChainRows db Bool.xor z xs) (right : ChainRows db Bool.xor b ys)
    (pairs : ChainFactorsEq db xs ys) :
    ∃ ss out,run db ss=some out ∧ ss.length≤cancelCost+binaryRuleCost*xs.length ∧
      WireEq out (chainEnd z xs) (chainEnd b ys) :=
  rewrite_then_tail (compose_cancel preEq l1 l2) left right pairs

theorem duplicate_then_tail {db : Formula} {a b x u z w : Nat} {xs ys : Chain}
    (preEq : WireEq db a b) (l1 : GateRows db u (andGate a x))
    (l2 : GateRows db z (andGate u x)) (r1 : GateRows db w (andGate b x))
    (left : ChainRows db (· && ·) z xs) (right : ChainRows db (· && ·) w ys)
    (pairs : ChainFactorsEq db xs ys) :
    ∃ ss out,run db ss=some out ∧ ss.length≤duplicateCost+binaryRuleCost*xs.length ∧
      WireEq out (chainEnd z xs) (chainEnd w ys) :=
  rewrite_then_tail (compose_duplicate preEq l1 l2 r1) left right pairs

end PvsNP.CNF.ResolutionProof
