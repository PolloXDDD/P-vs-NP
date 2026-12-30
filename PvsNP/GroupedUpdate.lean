import PvsNP.FastUpdate

/-!
Group the selected instruction by its independent fields. A field is
active exactly when every excluded action bit is false. The existing
one-hot action selector makes this equivalent to membership in the group.
No extra auxiliary variables are needed.
-/
set_option autoImplicit false
namespace PvsNP.GroupedUpdate
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (All Holds Selected model_flatMap)
open RowCNF (Slot Matches bitAt W symbolIndex)
open StepCNF (positive slots)
open Window (Coord Row Snapshot shift tick)
open SynthesisTable (Index Table decode)
open FastRead (actionId selected)
open TrialNormal (Instruction)

private def moveEq : DecidableEq Move := fun x y => by cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
local instance : DecidableEq Move := moveEq

inductive Field (q : Nat) where
  | halt (b : Bool)
  | step
  | state (s : Fin q)
  | write (b : Symbol)
  | input (d : Move)
  | head (d : Move)
  deriving DecidableEq

def fields {q : Nat} : Instruction q → List (Field q)
  | .halt b => [.halt b]
  | .step st b di dk => [.step,.state st,.write b,.input di,.head dk]

def groups (q : Nat) : List (Field q) :=
  [.halt false,.halt true,.step] ++
  (List.finRange q).map Field.state ++ Control.symbols.map Field.write ++
  Control.moves.map Field.input ++ Control.moves.map Field.head

theorem mem_groups {q : Nat} (f : Field q) : f ∈ groups q := by
  cases f <;> simp [groups,Control.symbols,Control.moves]
  all_goals first | (rename_i b; cases b <;> simp) | (rename_i b; cases b <;> simp; rename_i b; cases b <;> simp)

def excluded {q : Nat} (f : Field q) : List (Index q) :=
  (List.finRange (SynthesisTable.actionCount q)).filter fun i => decide (f ∉ fields (decode i))

def groupGuard {q : Nat} (B aux old : Nat) (f : Field q) : List Literal :=
  positive old (.result (symbolIndex none) : Slot q B) ::
    (excluded f).map (fun i => ⟨actionId aux i,false⟩)

theorem excluded_correct {q : Nat} (f : Field q) (i : Index q) :
    i ∈ excluded f ↔ f ∉ fields (decode i) := by simp [excluded]

theorem guard_correct {q B aux old : Nat} {a : Assignment} {s : Snapshot q B}
    {i : Index q} (hs : Matches a old s) (hi : Selected a (actionId aux) i) (f : Field q) :
    All a (groupGuard B aux old f) ↔ s.result=none ∧ f ∈ fields (decode i) := by
  constructor
  · intro h
    have hr := (StepCNF.positive_correct hs (.result (symbolIndex none))).mp
      (h _ (by simp [groupGuard]))
    have r : s.result=none := (StepCNF.symbolIndex_inj (of_decide_eq_true hr)).symm
    refine ⟨r,?_⟩
    apply Classical.byContradiction
    intro bad
    have hm : i ∈ excluded f := (excluded_correct f i).mpr bad
    have hno : a (actionId aux i)=false :=
      h ⟨actionId aux i,false⟩ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hm,rfl⟩))
    have hyes := (Clauses.selected_true hi (j:=i)).mpr rfl
    rw [hyes] at hno
    contradiction
  · rintro ⟨hr,hf⟩ l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · apply (StepCNF.positive_correct hs _).mpr
      simp [bitAt,hr]
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
      have neq : j≠i := by
        intro e; subst j
        exact (excluded_correct f i).mp hj hf
      simpa [Holds,neq] using hi j

/-- The old rest update is split by the fields that affect it. -/
def relevant {q B : Nat} (f : Field q) (z : Slot q B) : Bool :=
  match f,z with
  | .step,.cert _ | .step,.result _ | .state _,.state _ | .write _,.work _ _ => true
  | _,_ => false

def fieldSlot {q B : Nat} (g : List Literal) (old next : Nat) (f : Field q)
    (z : Slot q B) : Formula :=
  match f,z with
  | .step,.cert j => StepCNF.slotFormula g old next (fun _ => .copy) (.cert j : Slot q B)
  | .step,.result j => StepCNF.slotFormula g old next (fun _ => .value (decide (j=symbolIndex none))) (.result j : Slot q B)
  | .state st,.state j => StepCNF.slotFormula g old next (fun _ => .value (decide (j=st))) (.state j : Slot q B)
  | .write b,.work i v =>
    let head := positive old (.head i : Slot q B)
    StepCNF.slotFormula (g++[head]) old next (fun _ => .value (decide (v=symbolIndex b))) (.work i v : Slot q B) ++
    StepCNF.slotFormula (g++[Clauses.neg head]) old next (fun _ => .copy) (.work i v : Slot q B)
  | _,_ => []

def fieldFormula {q : Nat} (B : Nat) (g : List Literal) (old next : Nat) (f : Field q) : Formula :=
  match f with
  | .halt b => SymbolicStep.guarded (q:=q) (B:=B) g old next (some (StepCNF.haltUpdate b))
  | .input d => FastUpdate.moveFormula (B:=B) g (fun j => RowCNF.id old (.input j : Slot q B))
       (fun j => RowCNF.id next (.input j : Slot q B)) d
  | .head d => FastUpdate.moveFormula (B:=B) g (fun j => RowCNF.id old (.head j : Slot q B))
       (fun j => RowCNF.id next (.head j : Slot q B)) d
  | _ => (slots q B).flatMap (fieldSlot g old next f)

def FieldHolds {q B : Nat} (s u : Snapshot q B) : Field q → Prop
  | .halt b => ∀ z, bitAt u z=(StepCNF.haltUpdate b z).eval (bitAt s z)
  | .input d => shift d s.frame.input=some u.frame.input
  | .head d => shift d s.frame.head=some u.frame.head
  | .step => (∀ j : Coord B, bitAt u (.cert j)=bitAt s (.cert j)) ∧
      (∀ r : Fin 3, bitAt u (.result r)=decide (r=symbolIndex none))
  | .state st => ∀ j : Fin q, bitAt u (.state j)=decide (j=st)
  | .write b => ∀ (i : Coord B) (v : Fin 3),
      bitAt u (.work i v) = if i=s.frame.head then decide (v=symbolIndex b) else bitAt s (.work i v)

theorem field_correct {q B old next : Nat} {a : Assignment} {s u : Snapshot q B}
    (hs : Matches a old s) (hu : Matches a next u)
    (g : List Literal) (f : Field q) :
    Model a (fieldFormula B g old next f) ↔ (All a g → FieldHolds s u f) := by
  cases f with
  | halt b =>
    simp only [fieldFormula,SymbolicStep.guarded_correct,FieldHolds]
    constructor <;> intro h hg z
    · rw [←hu z,←hs z]; exact h hg z
    · rw [hu z,hs z]; exact h hg z
  | input d => exact FastUpdate.move_correct (fun j => hs (.input j)) (fun j => hu (.input j)) _ _
  | head d => exact FastUpdate.move_correct (fun j => hs (.head j)) (fun j => hu (.head j)) _ _
  | step =>
    simp only [fieldFormula,model_flatMap]
    constructor
    · intro h hg
      constructor
      · intro j
        have h' := h (.cert j) (StepCNF.mem_slots _)
        rw [fieldSlot,StepCNF.slotFormula_correct] at h'
        rw [←hu (.cert j),←hs (.cert j)]
        exact h' hg
      · intro j
        have h' := h (.result j) (StepCNF.mem_slots _)
        rw [fieldSlot,StepCNF.slotFormula_correct] at h'
        rw [←hu (.result j)]
        exact h' hg
    · intro h z _h
      cases z <;> simp only [fieldSlot]
      all_goals try solve | exact fun c hc => False.elim (List.not_mem_nil hc)
      · rename_i j
        rw [StepCNF.slotFormula_correct,hu (.cert j),hs (.cert j)]
        exact fun hg => (h hg).1 j
      · rename_i j
        rw [StepCNF.slotFormula_correct,hu (.result j)]
        exact fun hg => (h hg).2 j
  | state st =>
    simp only [fieldFormula,model_flatMap]
    constructor
    · intro h hg j
      have h' := h (.state j) (StepCNF.mem_slots _)
      rw [fieldSlot,StepCNF.slotFormula_correct] at h'
      rw [←hu (.state j)]
      exact h' hg
    · intro h z _h
      cases z <;> simp only [fieldSlot]
      all_goals try solve | exact fun c hc => False.elim (List.not_mem_nil hc)
      rename_i j
      rw [StepCNF.slotFormula_correct,hu (.state j)]
      exact fun hg => h hg j
  | write b =>
    simp only [fieldFormula,model_flatMap]
    have work (i : Coord B) (v : Fin 3) :
        Model a (fieldSlot g old next (.write b) (.work i v : Slot q B)) ↔
          (All a g → bitAt u (.work i v)=
            if i=s.frame.head then decide (v=symbolIndex b) else bitAt s (.work i v)) := by
      simp only [fieldSlot,model_append,StepCNF.slotFormula_correct,Clauses.all_append,
        Clauses.all_single,StepCNF.positive_correct hs,Clauses.holds_neg,bitAt,
        decide_eq_true_eq,StepCNF.Update.eval]
      rw [hu (.work i v),hs (.work i v)]
      by_cases eq : i=s.frame.head <;> simp [eq,bitAt]
    constructor
    · intro h hg i v
      exact (work i v).mp (h (.work i v) (StepCNF.mem_slots _)) hg
    · intro h z _h
      cases z with
      | work i v => exact (work i v).mpr (fun hg => h hg i v)
      | state _ | input _ | cert _ | head _ | result _ => simp [fieldSlot,Model]

def InstructionHolds {q B : Nat} (s u : Snapshot q B) : Instruction q → Prop
  | .halt b => FieldHolds s u (.halt b)
  | .step st b di dk =>
    shift di s.frame.input=some u.frame.input ∧ shift dk s.frame.head=some u.frame.head ∧
      FastUpdate.Rest s u st b

theorem fields_correct {q B : Nat} (s u : Snapshot q B) (i : Instruction q) :
    (∀ f ∈ fields i, FieldHolds s u f) ↔ InstructionHolds s u i := by
  cases i with
  | halt b => simp [fields,InstructionHolds]
  | step st b di dk =>
    constructor
    · intro h
      have hi := h (.input di) (by simp [fields])
      have hk := h (.head dk) (by simp [fields])
      have ht := h .step (by simp [fields])
      have hs := h (.state st) (by simp [fields])
      have hw := h (.write b) (by simp [fields])
      refine ⟨hi,hk,?_⟩
      intro z
      cases z with
      | input _ | head _ => trivial
      | cert j => exact (ht.1 j)
      | result j => exact (ht.2 j)
      | state j => exact hs j
      | work k sym =>
        have e := hw k sym
        by_cases eq : k=s.frame.head <;> simpa [StepCNF.stepUpdate,StepCNF.Update.eval,eq] using e
    · rintro ⟨hi,hk,hr⟩ f hf
      simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun j => hr (.cert j),fun j => hr (.result j)⟩
      · exact fun j => hr (.state j)
      · intro k sym
        have e := hr (.work k sym)
        by_cases eq : k=s.frame.head <;> simpa [StepCNF.stepUpdate,StepCNF.Update.eval,eq] using e
      · exact hi
      · exact hk

theorem running_equiv {q B old next : Nat} {a : Assignment} {s u : Snapshot q B}
    (hs : Matches a old s) (hu : Matches a next u) (g : List Literal) (i : Index q) :
    Model a (FastUpdate.runningFormula B g old next i) ↔
      (All a g → InstructionHolds s u (decode i)) := by
  cases he : decode i with
  | halt b =>
    simp only [FastUpdate.runningFormula,he,InstructionHolds,FieldHolds,SymbolicStep.guarded_correct]
    constructor <;> intro h hg z
    · rw [←hu z,←hs z]; exact h hg z
    · rw [hu z,hs z]; exact h hg z
  | step st b di dk =>
    simp only [FastUpdate.runningFormula,he,InstructionHolds,model_append,FastUpdate.rest_correct hs hu,
      FastUpdate.move_correct (fun j => hs (.input j)) (fun j => hu (.input j)),
      FastUpdate.move_correct (fun j => hs (.head j)) (fun j => hu (.head j))]
    exact ⟨fun ⟨⟨hi,hk⟩,hr⟩ hg => ⟨hi hg,hk hg,hr hg⟩,
      fun h => ⟨⟨fun hg => (h hg).1,fun hg => (h hg).2.1⟩,fun hg => (h hg).2.2⟩⟩

def groupedRunning (q B aux old next : Nat) : Formula :=
  (groups q).flatMap fun f => fieldFormula B (groupGuard B aux old f) old next f

theorem grouped_correct {q B aux old next : Nat} {a : Assignment} {s u : Snapshot q B}
    {i : Index q} (hs : Matches a old s) (hu : Matches a next u)
    (hi : Selected a (actionId aux) i) :
    Model a (groupedRunning q B aux old next) ↔
      (s.result=none → InstructionHolds s u (decode i)) := by
  rw [groupedRunning,model_flatMap]
  constructor
  · intro h hr
    apply (fields_correct s u _).mp
    intro f hf
    exact (field_correct hs hu _ f).mp (h f (mem_groups f))
      ((guard_correct hs hi f).mpr ⟨hr,hf⟩)
  · intro h f _
    apply (field_correct hs hu _ f).mpr
    intro hg
    obtain ⟨hr,hf⟩ := (guard_correct hs hi f).mp hg
    exact (fields_correct s u _).mpr (h hr) f hf

def updates (q B aux old next : Nat) : Formula :=
  FastUpdate.haltedFormula q B old next false ++ FastUpdate.haltedFormula q B old next true ++
    groupedRunning q B aux old next

theorem updates_equivalent {q B aux old next : Nat} {a : Assignment} {s u : Snapshot q B}
    {i : Index q} (hs : Matches a old s) (hu : Matches a next u)
    (hi : Selected a (actionId aux) i) :
    Model a (updates q B aux old next) ↔ Model a (FastUpdate.updates q B aux old next) := by
  simp only [updates,FastUpdate.updates,model_append,grouped_correct hs hu hi,model_flatMap]
  constructor
  · rintro ⟨halted,h⟩
    refine ⟨halted,?_⟩
    intro j _
    apply (running_equiv hs hu _ j).mpr
    intro hg
    obtain ⟨hr,rfl⟩ := (FastUpdate.run_guard hs hi).mp hg
    exact h hr
  · rintro ⟨halted,h⟩
    refine ⟨halted,?_⟩
    intro hr
    exact (running_equiv hs hu _ i).mp (h i (by simp)) ((FastUpdate.run_guard hs hi).mpr ⟨hr,rfl⟩)

def formula (q B aux base old next xb : Nat) : Formula :=
  FastRead.formula q B aux old xb base ++ updates q B aux old next

theorem formula_correct {q B aux base old next xb : Nat} {a : Assignment} {s u : Snapshot q B}
    {t : Table q} {x w : Row B} (hq : 0<q) (hs : Matches a old s) (hu : Matches a next u)
    (hx : TapeCNF.TapeMatches a xb x) (ht : SynthesisTable.Matches a base t) :
    Model a (formula q B aux base old next xb) ↔
      Selected a (FastRead.inputId aux) (symbolIndex (x s.frame.input)) ∧
      Selected a (FastRead.workId aux) (symbolIndex (s.frame.work s.frame.head)) ∧
      Selected a (actionId aux) (selected t x s) ∧
      tick (TrialNormal.machine hq (SynthesisTable.program t)) x w s=some u := by
  rw [formula,model_append,FastRead.formula_correct hs hx ht]
  constructor
  · rintro ⟨⟨hi,hw,ha⟩,h⟩
    exact ⟨hi,hw,ha,(FastUpdate.updates_correct hq hs hu ha).mp ((updates_equivalent hs hu ha).mp h)⟩
  · rintro ⟨hi,hw,ha,h⟩
    exact ⟨⟨hi,hw,ha⟩,(updates_equivalent hs hu ha).mpr ((FastUpdate.updates_correct hq hs hu ha).mpr h)⟩

theorem nested_sum {α β : Type} (xs : List α) (ys : List β) (n : Nat) :
    (xs.flatMap (fun _ => ys.map (fun _ => n))).sum=xs.length*(ys.length*n) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,List.sum_append,StepCNF.sum_constant,ih,Nat.succ_mul,Nat.add_comm]

theorem field_count_step (q B old next : Nat) (g : List Literal) :
    (fieldFormula B g old next (.step : Field q)).length=2*W B+3 := by
  simp [fieldFormula,slots,fieldSlot,StepCNF.slotFormula,Clauses.copy,Clauses.implies,
    List.length_flatMap,List.map_flatMap,Function.comp_def,StepCNF.sum_constant,Nat.mul_comm,nested_sum]

theorem field_count_state {q : Nat} (B old next : Nat) (g : List Literal) (st : Fin q) :
    (fieldFormula B g old next (.state st)).length=q := by
  simp [fieldFormula,slots,fieldSlot,StepCNF.slotFormula,Clauses.implies,
    List.length_flatMap,List.map_flatMap,Function.comp_def,StepCNF.sum_constant,nested_sum]

theorem field_count_write (q B old next : Nat) (g : List Literal) (b : Symbol) :
    (fieldFormula B g old next (.write b : Field q)).length=9*W B := by
  simp [fieldFormula,slots,fieldSlot,StepCNF.slotFormula,Clauses.copy,Clauses.implies,
    List.length_flatMap,List.map_flatMap,Function.comp_def,StepCNF.sum_constant,Nat.mul_comm,nested_sum]

theorem group_bound (q B aux old next : Nat) :
    (groupedRunning q B aux old next).length≤4*RowCNF.width q B+q*q+35*W B+3 := by
  have hf := FastUpdate.guarded_some_bound (q:=q) (B:=B) (groupGuard B aux old (.halt false : Field q)) old next (StepCNF.haltUpdate false)
  have ht := FastUpdate.guarded_some_bound (q:=q) (B:=B) (groupGuard B aux old (.halt true : Field q)) old next (StepCNF.haltUpdate true)
  simp only [groupedRunning,groups,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.length_append]
  simp only [List.flatMap_map,field_count_step]
  have st := StepCNF.flatMap_length_const (List.finRange q)
    (fun s => fieldFormula B (groupGuard B aux old (.state s : Field q)) old next (.state s)) q
    (fun s _ => field_count_state _ _ _ _ s)
  have wr := StepCNF.flatMap_length_const Control.symbols
    (fun b => fieldFormula B (groupGuard B aux old (.write b : Field q)) old next (.write b : Field q)) (9*W B)
    (fun b _ => field_count_write q B old next _ b)
  have ip := StepCNF.flatMap_length_const Control.moves
    (fun d => fieldFormula B (groupGuard B aux old (.input d : Field q)) old next (.input d : Field q)) (W B)
    (fun d _ => FastUpdate.move_count _ _ _ _)
  have wp := StepCNF.flatMap_length_const Control.moves
    (fun d => fieldFormula B (groupGuard B aux old (.head d : Field q)) old next (.head d : Field q)) (W B)
    (fun d _ => FastUpdate.move_count _ _ _ _)
  rw [st,wr,ip,wp]
  simp only [List.length_nil,List.length_finRange,show Control.symbols.length=3 from rfl,show Control.moves.length=3 from rfl]
  simp only [fieldFormula]
  omega

theorem updates_bound (q B aux old next : Nat) :
    (updates q B aux old next).length≤8*RowCNF.width q B+q*q+35*W B+3 := by
  have hf := FastUpdate.guarded_some_bound (q:=q) (B:=B)
      [positive old (.result (symbolIndex (some false)) : Slot q B)] old next (fun _ => .copy)
  have ht := FastUpdate.guarded_some_bound (q:=q) (B:=B)
      [positive old (.result (symbolIndex (some true)) : Slot q B)] old next (fun _ => .copy)
  have hg := group_bound q B aux old next
  simp only [updates,List.length_append,FastUpdate.haltedFormula]
  omega

def clauseBound (q B : Nat) : Nat :=
  24+SynthesisTable.actionCount q*SynthesisTable.actionCount q+41*W B+
    9*q*SynthesisTable.actionCount q+8*RowCNF.width q B+q*q

theorem clause_bound (q B aux base old next xb : Nat) :
    (formula q B aux base old next xb).length≤clauseBound q B := by
  have h := updates_bound q B aux old next
  simp only [formula,FastRead.formula,List.length_append,FastRead.input_count,FastRead.work_count,
    FastRead.lookup_count,Clauses.oneHot_clauses,clauseBound]
  omega

end PvsNP.GroupedUpdate
