import PvsNP.ResolutionDerivedReplay

/-! The constant-one row is the terminal contradiction of the
actual polynomial calculus. Connect that row to the actual empty
clause of numbered resolution, not just a semantic contradiction. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly constant)
open PvsNP.CircuitCNF (constraints gateFormula)

def xorPinsPremises (a b : Bool) : Formula :=
  constraints 2 [xorGate 0 1]++[wireUnit 0 a,wireUnit 1 b]

theorem xor_pins_bounded (a b : Bool) : BooleanPolynomial.Bounded 3 (xorPinsPremises a b) := by
  intro c hc l hl
  simp [xorPinsPremises,constraints,xorGate,gateFormula,wireUnit] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl|rfl <;> simp

theorem xor_pins_entails (a b : Bool) (v : Nat→Bool)
    (h : Residual.satisfies v (xorPinsPremises a b)) : v 2=Bool.xor a b := by
  obtain ⟨g,u⟩ := (PvsNP.CircuitCNF.model_append v _ _).mp h
  have h0 := (wire_unit_model v 0 a).mp (u _ (by simp))
  have h1 := (wire_unit_model v 1 b).mp (u _ (by simp))
  have e := (PvsNP.CircuitCNF.gate_correct v 2 (xorGate 0 1)).mp (by simpa [constraints] using g)
  simpa [xorGate,PvsNP.CircuitCNF.Gate.eval,h0,h1] using e

theorem compose_xor_pins {db : Formula} {a b z : Nat} {x y : Bool}
    (g : GateRows db z (xorGate a b)) (p : WirePin db a x) (q : WirePin db b y) :
    PinProof db z (Bool.xor x y) (localSteps 6 3) := by
  let r := localMap [a,b,z]
  have cov : LiveCovered (rename r (xorPinsPremises x y)) db := by
    change LiveCovered (gateFormula z (xorGate a b)++([wireUnit a x]++[wireUnit b y])) db
    exact live_append.mpr ⟨g,live_append.mpr ⟨pin_live p,pin_live q⟩⟩
  exact live_alias_unit (xor_pins_bounded x y) (by cases x <;> cases y <;> decide : (xorPinsPremises x y).length≤6)
    cov (xor_pins_entails x y)

theorem unit_conflict {db : Formula} {w : Nat}
    (p : WirePin db w true) (q : WirePin db w false) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ []∈out := by
  obtain ⟨a,ha,ap⟩ := p (wireUnit w true) (by simp)
  obtain ⟨b,hb,bp⟩ := q (wireUnit w false) (by simp)
  have v : valid w (wireUnit w true) (wireUnit w false)=true := by
    simp [valid,wireUnit,VariableElimination.has]
  obtain ⟨ss,out,c,ok,mem,sub,len⟩ := resolve_covered v ha hb ap bp
  have empty : VariableElimination.resolve w (wireUnit w true) (wireUnit w false)=[] := by
    simp [VariableElimination.resolve,VariableElimination.strip,wireUnit]
  rw [empty] at sub
  have eq : c=[] := by
    cases c with
    | nil => rfl
    | cons l ls => have bad := sub l (by simp); simp at bad
  exact ⟨ss,out,ok,len,eq ▸ mem⟩

theorem constant_one_alignment {n : Nat} {ms : List MonomialPlan}
    (h : RowAlignment (constant n 1) ms) :
    ∃ m,ms=[m] ∧ m.factors=[] := by
  change ms.map MonomialPlan.support=[maskFactors 0 (List.replicate n false)] at h
  rw [mask_factors_false] at h
  have e : ms.map MonomialPlan.support=[[]] := h
  cases ms with
  | nil => simp at e
  | cons m ms =>
    obtain ⟨sup,tail⟩ := List.cons.inj e
    have rem : ms=[] := by simpa using tail
    have factors : m.factors=[] := by
      cases k : m.factors with
      | nil => rfl
      | cons a as =>
        have mem : a∈m.factors := by simp [k]
        have h' : a∈m.support := (normalize_and_mem _ _).mpr mem
        rw [sup] at h'
        simp at h'
    exact ⟨m,by simp [rem],factors⟩

/-- The original row aligned to constant one has a genuine true
unit from its actual empty-product AND and singleton XOR. If it
was already proved zero by the source simulation, the checked
resolution proof obtains the literal empty clause. -/
theorem constant_one_refutation {db : Formula} {n : Nat} {w : RowWires}
    (h : w.Proved db n (constant n 1)) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 6 3+1 ∧ []∈out := by
  rcases w with ⟨start,ms⟩
  obtain ⟨m,hm,hf⟩ := constant_one_alignment h.1.1
  change ms=[m] at hm
  subst ms
  have mv := h.1.2.1 m (by simp)
  have mb : BlockRows db false m.start m.factors := by
    apply block_rows
    intro c hc
    apply mv.2.2.2
    change c∈constraints m.start (planGates false m.start (m.factors::m.states))
    rw [plan_constraints_cons]
    exact List.mem_append_left _ hc
  have one : WirePin db m.output true := by
    unfold MonomialPlan.output blockOutput
    rw [hf]
    exact mb.1
  have xor : GateRows db (start+1) (xorGate start m.output) := h.1.2.2.2.1
  obtain ⟨ps,mid,ok,len,pin⟩ := compose_xor_pins xor h.1.2.2.1 one
  have oldZero : WirePin db (start+1) false := h.2
  have truePin : WirePin mid (start+1) true := pin
  obtain ⟨qs,out,check,bound,empty⟩ := unit_conflict truePin (oldZero.extend (run_subset ok))
  refine ⟨ps++qs,out,?_,?_,empty⟩
  · rw [run_append,ok]
    exact check
  · rw [List.length_append]
    omega

theorem table_constant_refutation {db : Formula} {n fresh : Nat} {rows : List Poly}
    {wires : List RowWires} (tab : RowTable db n fresh rows wires)
    (one : constant n 1∈rows) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 6 3+1 ∧ []∈out := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp one
  obtain ⟨w,_,_,proved,_⟩ := tab.2 i (constant n 1) hi
  exact constant_one_refutation proved

end PvsNP.CNF.ResolutionProof
