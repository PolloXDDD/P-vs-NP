import PvsNP.ExtendedTraceComplexity

/-! A width-three CNF bridge with one ordered OR accumulator for
each rectangular source clause. Inactive literal slots are identity
gates; active slots consume exactly the represented literal. -/
set_option autoImplicit false
namespace PvsNP.CNF.WidthThree
open PvsNP.CircuitCNF (Gate Model WellFormed constraints gateFormula)
open ExtendedResolution.Trace (paddedGateFormula paddedConstraints padded_mem padded_width padded_length)
open ResolutionProof.Trace (Shape literalSlot slotActive slotLiteral original)

abbrev Slots := List (Option Literal)
abbrev SlotRows := List Slots

def slotRead (s : Shape) (p : Bits) (j k : Nat) : Option Literal :=
  let w := literalSlot s p j k
  if slotActive w then some (slotLiteral w) else none

def readSlots (s : Shape) (p : Bits) (j : Nat) : Slots :=
  (List.range s.q).map (slotRead s p j)

def readRows (s : Shape) (p : Bits) : SlotRows :=
  (List.range s.m).map (readSlots s p)

def clausesOf (rows : SlotRows) : Formula :=
  rows.map (fun c => c.filterMap id)

theorem read_slots_length (s : Shape) (p : Bits) (j : Nat) :
    (readSlots s p j).length=s.q := by simp [readSlots]

theorem read_rows_length (s : Shape) (p : Bits) :
    (readRows s p).length=s.m := by simp [readRows]

theorem read_slots_clause (s : Shape) (p : Bits) (j : Nat) :
    (readSlots s p j).filterMap id=ResolutionProof.Trace.originalClause s p j := by
  simp [readSlots,ResolutionProof.Trace.originalClause,List.filterMap_map]
  rfl

theorem read_rows_clauses (s : Shape) (p : Bits) :
    clausesOf (readRows s p)=original s p := by
  simp [clausesOf,readRows,original,List.map_map,read_slots_clause]

def slotGate (a : Nat) : Option Literal→Gate
  | none => .unary a id
  | some l => .binary a l.index fun prev v => prev || (v==l.positive)

def tailGates (a : Nat) : Slots→List Gate
  | [] => []
  | l::ls => slotGate a l::tailGates (a+1) ls

def blockGates (a : Nat) (ls : Slots) : List Gate :=
  .constant false::tailGates a ls

def blockFormula (a : Nat) (ls : Slots) : Formula :=
  paddedConstraints a (blockGates a ls)++[[⟨a+ls.length,true⟩]]

def rowsGates (a : Nat) : SlotRows→List Gate
  | [] => []
  | ls::rows => blockGates a ls++rowsGates (a+ls.length+1) rows

def reduceRows (a : Nat) : SlotRows→Formula
  | [] => []
  | ls::rows => blockFormula a ls++reduceRows (a+ls.length+1) rows

def transformed (n : Nat) (s : Shape) (p : Bits) : Formula :=
  reduceRows n (readRows s p)

theorem tail_gates_length (a : Nat) (ls : Slots) :
    (tailGates a ls).length=ls.length := by
  induction ls generalizing a with
  | nil => rfl
  | cons l ls ih => simp [tailGates,ih]

theorem block_gates_length (a : Nat) (ls : Slots) :
    (blockGates a ls).length=ls.length+1 := by
  simp [blockGates,tail_gates_length]

theorem tail_gates_wf {a n : Nat} {ls : Slots}
    (le : n≤a) (bd : ∀ l, some l∈ls→l.index<n) :
    WellFormed (a+1) (tailGates a ls) := by
  induction ls generalizing a with
  | nil => trivial
  | cons l ls ih =>
    have tail := ih (a := a+1) (by omega) (fun t ht => bd t (by simp [ht]))
    cases l with
    | none => exact ⟨by change a<a+1; omega,tail⟩
    | some l =>
      have lt := bd l (by simp)
      exact ⟨⟨by omega,by omega⟩,tail⟩

theorem block_gates_wf {a n : Nat} {ls : Slots}
    (le : n≤a) (bd : ∀ l,some l∈ls→l.index<n) :
    WellFormed a (blockGates a ls) :=
  ⟨trivial,tail_gates_wf le bd⟩

theorem gate_rows_wf {a n : Nat} {rows : SlotRows}
    (le : n≤a) (bd : BooleanPolynomial.Bounded n (clausesOf rows)) :
    WellFormed a (rowsGates a rows) := by
  induction rows generalizing a with
  | nil => trivial
  | cons ls rows ih =>
    have head : ∀ l,some l∈ls→l.index<n := by
      intro l hl
      apply bd (ls.filterMap id) (by simp [clausesOf]) l
      exact List.mem_filterMap.mpr ⟨some l,hl,rfl⟩
    have tail : BooleanPolynomial.Bounded n (clausesOf rows) :=
      fun c hc l hl => bd c (by simp [clausesOf] at hc ⊢; exact Or.inr hc) l hl
    change WellFormed a (blockGates a ls++rowsGates (a+ls.length+1) rows)
    apply BooleanPolynomial.Calculus.Closure.wf_append (block_gates_wf le head)
    rw [block_gates_length,←Nat.add_assoc]
    exact ih (by omega) tail

def holdsSlots (v : Nat→Bool) (ls : Slots) : Bool :=
  ls.any fun l => match l with
    | none => false
    | some l => v l.index==l.positive

theorem slots_holds_exact (v : Nat→Bool) (ls : Slots) :
    holdsSlots v ls=true ↔ ∃ l∈ls.filterMap id,v l.index=l.positive := by
  constructor
  · intro h
    obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp h
    cases t with
    | none => contradiction
    | some l =>
      exact ⟨l,List.mem_filterMap.mpr ⟨some l,ht,rfl⟩,beq_iff_eq.mp yes⟩
  · rintro ⟨l,hl,yes⟩
    obtain ⟨t,ht,e⟩ := List.mem_filterMap.mp hl
    change t=some l at e
    subst t
    exact List.any_eq_true.mpr ⟨some l,ht,beq_iff_eq.mpr yes⟩

theorem tail_gate_model {v : Nat→Bool} {a : Nat} {ls : Slots}
    (h : Model v (constraints (a+1) (tailGates a ls))) :
    v (a+ls.length)=(v a || holdsSlots v ls) := by
  induction ls generalizing a with
  | nil => simp [holdsSlots]
  | cons l ls ih =>
    change Model v (gateFormula (a+1) (slotGate a l)++
      constraints (a+1+1) (tailGates (a+1) ls)) at h
    obtain ⟨g,t⟩ := (PvsNP.CircuitCNF.model_append _ _ _).mp h
    have eq := (PvsNP.CircuitCNF.gate_correct v (a+1) (slotGate a l)).mp g
    have tail := ih t
    rw [List.length_cons,show a+(ls.length+1)=a+1+ls.length by omega,tail,eq]
    cases l <;> simp [slotGate,PvsNP.CircuitCNF.Gate.eval,holdsSlots,Bool.or_assoc]

theorem block_gate_model {v : Nat→Bool} {a : Nat} {ls : Slots}
    (h : Model v (constraints a (blockGates a ls))) :
    v (a+ls.length)=holdsSlots v ls := by
  change Model v (gateFormula a (.constant false)++constraints (a+1) (tailGates a ls)) at h
  obtain ⟨g,t⟩ := (PvsNP.CircuitCNF.model_append _ _ _).mp h
  have zero : v a=false := (PvsNP.CircuitCNF.gate_correct v a (.constant false)).mp g
  rw [tail_gate_model t,zero,Bool.false_or]

theorem padded_model {v : Nat→Bool} {a : Nat} {gs : List Gate} :
    Model v (paddedConstraints a gs) ↔ Model v (constraints a gs) := by
  constructor <;> intro h c hc
  · exact h c ((padded_mem a gs c).mpr hc)
  · exact h c ((padded_mem a gs c).mp hc)

theorem block_model {v : Nat→Bool} {a : Nat} {ls : Slots}
    (h : Model v (blockFormula a ls)) : ∃ l∈ls.filterMap id,v l.index=l.positive := by
  obtain ⟨g,t⟩ := (PvsNP.CircuitCNF.model_append _ _ _).mp h
  have pin : v (a+ls.length)=true := by simpa [Model] using t
  exact (slots_holds_exact v ls).mp ((block_gate_model (padded_model.mp g)).symm.trans pin)

theorem reduced_model {v : Nat→Bool} {a : Nat} {rows : SlotRows}
    (h : Model v (reduceRows a rows)) : Model v (clausesOf rows) := by
  induction rows generalizing a with
  | nil => simp [clausesOf,Model]
  | cons ls rows ih =>
    obtain ⟨g,t⟩ := (PvsNP.CircuitCNF.model_append _ _ _).mp h
    intro c hc
    change c∈(ls.filterMap id)::clausesOf rows at hc
    rcases List.mem_cons.mp hc with rfl|h
    · exact block_model g
    · exact ih t c h

theorem rows_model_lift {v : Nat→Bool} {a : Nat} {rows : SlotRows}
    (g : Model v (constraints a (rowsGates a rows)))
    (h : Model v (clausesOf rows)) : Model v (reduceRows a rows) := by
  induction rows generalizing a with
  | nil => simp [reduceRows,Model]
  | cons ls rows ih =>
    change Model v (constraints a (blockGates a ls++rowsGates (a+ls.length+1) rows)) at g
    rw [ExtendedResolution.constraints_append,block_gates_length,←Nat.add_assoc] at g
    obtain ⟨head,tail⟩ := (PvsNP.CircuitCNF.model_append _ _ _).mp g
    have sat : ∃ l∈ls.filterMap id,v l.index=l.positive := h _ (by simp [clausesOf])
    have pin := (block_gate_model head).trans ((slots_holds_exact v ls).mpr sat)
    have block : Model v (blockFormula a ls) :=
      (PvsNP.CircuitCNF.model_append _ _ _).mpr ⟨padded_model.mpr head,by simpa [Model] using pin⟩
    have rest : Model v (clausesOf rows) := fun c hc => h c (by simp [clausesOf] at hc ⊢; exact Or.inr hc)
    exact (PvsNP.CircuitCNF.model_append _ _ _).mpr ⟨block,ih tail rest⟩

theorem reduced_sat {n : Nat} {rows : SlotRows}
    (bd : BooleanPolynomial.Bounded n (clausesOf rows)) :
    Satisfiable (reduceRows n rows) ↔ Satisfiable (clausesOf rows) := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,reduced_model h⟩
  · rintro ⟨v,h⟩
    let gs := rowsGates n rows
    let w := PvsNP.CircuitCNF.run n v gs
    have wf := gate_rows_wf (Nat.le_refl n) bd
    have model : Model w (constraints n gs) := PvsNP.CircuitCNF.run_models _ _ _ wf
    have old : Model w (clausesOf rows) := by
      intro c hc
      obtain ⟨l,hl,yes⟩ := h c hc
      exact ⟨l,hl,(PvsNP.CircuitCNF.run_before _ _ _ _ (bd c hc l hl)).trans yes⟩
    exact ⟨w,rows_model_lift model old⟩

theorem transformed_sat {n : Nat} {s : Shape} {p : Bits}
    (bd : BooleanPolynomial.Bounded n (original s p)) :
    Satisfiable (transformed n s p) ↔ Satisfiable (original s p) := by
  rw [←read_rows_clauses s p] at bd ⊢
  exact reduced_sat bd

theorem block_width (a : Nat) (ls : Slots) : ∀ c∈blockFormula a ls,c.length≤3 := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact padded_width _ _ c h
  · simp at h
    subst c
    exact (by decide : 1≤3)

theorem reduced_width (a : Nat) (rows : SlotRows) : ∀ c∈reduceRows a rows,c.length≤3 := by
  induction rows generalizing a with
  | nil => simp [reduceRows]
  | cons ls rows ih =>
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact block_width a ls c h
    · exact ih _ c h

end PvsNP.CNF.WidthThree
