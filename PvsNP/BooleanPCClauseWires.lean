import PvsNP.BooleanPCResolutionWires

/-! Ordered gates naming the falsity of an arbitrary clause.
The circuit uses a true accumulator, one literal-falsity gate
and one conjunction gate for every occurrence. It treats aliases,
repetition, tautologies and the empty clause exactly. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed Model constraints gateFormula run)
open ParityProjection (value)

def literalGate (l : Literal) : Gate := .unary l.index (fun b => !(b==l.positive))

def clauseTail (acc : Nat) : Clause → List Gate
  | [] => []
  | l::ls => literalGate l::joinGate acc (acc+1)::clauseTail (acc+2) ls

def clauseGates (start : Nat) (c : Clause) : List Gate :=
  Gate.constant true::clauseTail start c

def clauseWire (start : Nat) (c : Clause) : Nat := start+2*c.length

def falseWord (a : Nat→Bool) (c : Clause) : Bool :=
  c.all fun l => !(a l.index==l.positive)

theorem clause_tail_length (acc : Nat) (c : Clause) :
    (clauseTail acc c).length=2*c.length := by
  induction c generalizing acc with
  | nil => rfl
  | cons l ls ih => simp [clauseTail,ih]; omega

theorem clause_gates_length (start : Nat) (c : Clause) :
    (clauseGates start c).length=1+2*c.length := by
  simp [clauseGates,clause_tail_length,Nat.add_comm]

theorem clause_tail_wf {acc : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<acc+1) : WellFormed (acc+1) (clauseTail acc c) := by
  induction c generalizing acc with
  | nil => trivial
  | cons l ls ih =>
    change l.index<acc+1 ∧ (acc<acc+1+1 ∧ acc+1<acc+1+1) ∧
      WellFormed (acc+1+1+1) (clauseTail (acc+2) ls)
    refine ⟨bd l (by simp),⟨by omega,by omega⟩,?_⟩
    exact ih (fun l hl => Nat.lt_trans (bd l (by simp [hl])) (by omega))

theorem clause_gates_wf {start : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<start) : WellFormed start (clauseGates start c) := by
  exact ⟨trivial,clause_tail_wf (fun l hl => Nat.lt_trans (bd l hl) (by omega))⟩

theorem clause_tail_model_value {acc : Nat} {c : Clause} {a : Nat→Bool}
    (h : Model a (constraints (acc+1) (clauseTail acc c))) :
    a (clauseWire acc c)=(a acc && falseWord a c) := by
  induction c generalizing acc with
  | nil => simp [clauseWire,falseWord]
  | cons l ls ih =>
    change Model a (gateFormula (acc+1) (literalGate l)++
      (gateFormula (acc+1+1) (joinGate acc (acc+1))++constraints (acc+1+1+1) (clauseTail (acc+2) ls))) at h
    rw [PvsNP.CircuitCNF.model_append,PvsNP.CircuitCNF.model_append,
      PvsNP.CircuitCNF.gate_correct,PvsNP.CircuitCNF.gate_correct] at h
    obtain ⟨lit,joined,tail⟩ := h
    change a (acc+1)= !(a l.index==l.positive) at lit
    change a (acc+2)=(a acc && a (acc+1)) at joined
    have z := ih (acc := acc+2) tail
    have index : clauseWire acc (l::ls)=clauseWire (acc+2) ls := by
      simp [clauseWire,Nat.mul_add]; omega
    rw [index,z,joined,lit]
    simp [falseWord,Bool.and_assoc]

theorem clause_gate_model_value {start : Nat} {c : Clause} {a : Nat→Bool}
    (h : Model a (constraints start (clauseGates start c))) :
    a (clauseWire start c)=falseWord a c := by
  change Model a (gateFormula start (.constant true)++constraints (start+1) (clauseTail start c)) at h
  rw [PvsNP.CircuitCNF.model_append,PvsNP.CircuitCNF.gate_correct] at h
  have head : a start=true := h.1
  rw [clause_tail_model_value h.2,head,Bool.true_and]

theorem false_word_bits (a : Bits) (c : Clause) :
    falseWord (value a) c= !clauseSat a c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change (!(value a l.index==l.positive) && falseWord (value a) ls)=
      !(litSat a l || clauseSat a ls)
    rw [ih]
    change (!(litSat a l) && !(clauseSat a ls))=_
    cases litSat a l <;> cases clauseSat a ls <;> rfl

theorem clause_wire_gate_value {m start : Nat} {c : Clause} {a : Bits}
    (al : a.length=m) (bd : ∀ l∈c,l.index<start)
    (bound : start+(clauseGates start c).length≤m)
    (z : ZeroModel a (gateEquations m start (clauseGates start c))) :
    value a (clauseWire start c)= !clauseSat a c := by
  have model := (gate_model_iff al (clause_gates_wf bd) bound).mp z
  rw [clause_gate_model_value model,false_word_bits]

theorem clause_run_value {start : Nat} {c : Clause} (a : Nat→Bool)
    (bd : ∀ l∈c,l.index<start) :
    run start a (clauseGates start c) (clauseWire start c)=falseWord a c := by
  have wf := clause_gates_wf bd
  rw [clause_gate_model_value (PvsNP.CircuitCNF.run_models _ _ _ wf)]
  unfold falseWord
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h l hl
    have e := h l hl
    rw [PvsNP.CircuitCNF.run_before _ _ _ _ (bd l hl)] at e
    exact e
  · intro h l hl
    rw [PvsNP.CircuitCNF.run_before _ _ _ _ (bd l hl)]
    exact h l hl

theorem false_word_append (a : Nat→Bool) (c e : Clause) :
    falseWord a (c++e)= (falseWord a c && falseWord a e) := by
  simp [falseWord,List.all_append]

theorem false_word_iff_not_holds (a : Nat→Bool) (c : Clause) :
    falseWord a c=true ↔ ¬VariableElimination.holds a c := by
  simp [falseWord,VariableElimination.holds,List.all_eq_true]

theorem false_word_split (a : Nat→Bool) (x : Nat) (c : Clause) :
    falseWord a c =
      (!VariableElimination.has x (a x) c && falseWord a (VariableElimination.strip x c)) := by
  have same : VariableElimination.override a x (a x)=a := by
    funext i
    by_cases e : i=x <;> simp [VariableElimination.override,e]
  have h := VariableElimination.holds_override a x (a x) c
  rw [same] at h
  apply Bool.eq_iff_iff.mpr
  rw [false_word_iff_not_holds,Bool.and_eq_true, false_word_iff_not_holds,h]
  cases VariableElimination.has x (a x) c <;> simp

theorem false_word_pivot {a : Nat→Bool} {x : Nat} {p n : Clause}
    (valid : ResolutionProof.valid x p n=true) :
    falseWord a p=(!a x && falseWord a (VariableElimination.strip x p)) ∧
      falseWord a n=(a x && falseWord a (VariableElimination.strip x n)) := by
  obtain ⟨pt,pf,nt,nf⟩ := (ResolutionProof.valid_iff x p n).mp valid
  constructor
  · rw [false_word_split a x p]
    cases a x <;> simp [pt,pf]
  · rw [false_word_split a x n]
    cases a x <;> simp [nt,nf]

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
