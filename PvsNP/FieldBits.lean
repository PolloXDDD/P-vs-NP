import PvsNP.GroupedUpdate

/-!
Materialize instruction-field predicates once per edge. This replaces
the long complement guards in the grouped reference by two literals.
-/
set_option autoImplicit false
namespace PvsNP.FieldBits
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (All Holds Selected model_flatMap)
open RowCNF (Slot Matches symbolIndex)
open Window (Snapshot Row tick)
open SynthesisTable (Table Index decode)
open FastRead (actionId selected)
open GroupedUpdate (Field fields groups fieldFormula FieldHolds)

def moveIndex : Move → Nat
  | .left => 0 | .stay => 1 | .right => 2

theorem move_lt (d : Move) : moveIndex d<3 := by cases d <;> decide

theorem move_inj {d e : Move} (h : moveIndex d=moveIndex e) : d=e := by
  cases d <;> cases e <;> simp [moveIndex] at h ⊢

def width (q : Nat) := q+12

def offset {q : Nat} : Field q → Nat
  | .halt b => if b then 1 else 0
  | .step => 2
  | .state st => 3+st.val
  | .write b => 3+q+(symbolIndex b).val
  | .input d => 6+q+moveIndex d
  | .head d => 9+q+moveIndex d

def id {q : Nat} (base : Nat) (f : Field q) := base+offset f

theorem offset_lt {q : Nat} (f : Field q) : offset f<width q := by
  cases f with
  | halt b => cases b <;> simp [offset,width] <;> omega
  | step => simp [offset,width]
  | state st => simp [offset,width]; omega
  | write b => have lt := (symbolIndex b).isLt; simp [offset,width]; omega
  | input d => have lt := move_lt d; simp [offset,width]; omega
  | head d => have lt := move_lt d; simp [offset,width]; omega

theorem offset_inj {q : Nat} {f g : Field q} (e : offset f=offset g) : f=g := by
  cases f <;> cases g
  case halt.halt x y =>
    cases x <;> cases y <;> simp_all [offset] <;> omega
  case halt.step x =>
    cases x <;> simp_all [offset] <;> omega
  case halt.state x y =>
    cases x <;> simp_all [offset] <;> omega
  case halt.write x y =>
    have hy := (symbolIndex y).isLt
    cases x <;> simp_all [offset] <;> omega
  case halt.input x y =>
    have hy := move_lt y
    cases x <;> simp_all [offset] <;> omega
  case halt.head x y =>
    have hy := move_lt y
    cases x <;> simp_all [offset] <;> omega
  case step.halt y =>
    cases y <;> simp_all [offset] <;> omega
  case step.step  =>
    simp_all [offset] <;> omega
  case step.state y =>
    simp_all [offset] <;> omega
  case step.write y =>
    have hy := (symbolIndex y).isLt
    simp_all [offset] <;> omega
  case step.input y =>
    have hy := move_lt y
    simp_all [offset] <;> omega
  case step.head y =>
    have hy := move_lt y
    simp_all [offset] <;> omega
  case state.halt x y =>
    cases y <;> simp_all [offset] <;> omega
  case state.step x =>
    simp_all [offset] <;> omega
  case state.state x y =>
    congr 1
    apply Fin.ext
    simp [offset] at e
    exact e
  case state.write x y =>
    have hy := (symbolIndex y).isLt
    simp_all [offset] <;> omega
  case state.input x y =>
    have hy := move_lt y
    simp_all [offset] <;> omega
  case state.head x y =>
    have hy := move_lt y
    simp_all [offset] <;> omega
  case write.halt x y =>
    have hx := (symbolIndex x).isLt
    cases y <;> simp_all [offset] <;> omega
  case write.step x =>
    have hx := (symbolIndex x).isLt
    simp_all [offset] <;> omega
  case write.state x y =>
    have hx := (symbolIndex x).isLt
    simp_all [offset] <;> omega
  case write.write x y =>
    congr 1
    apply StepCNF.symbolIndex_inj
    apply Fin.ext
    simp [offset] at e
    exact e
  case write.input x y =>
    have hx := (symbolIndex x).isLt
    have hy := move_lt y
    simp_all [offset] <;> omega
  case write.head x y =>
    have hx := (symbolIndex x).isLt
    have hy := move_lt y
    simp_all [offset] <;> omega
  case input.halt x y =>
    have hx := move_lt x
    cases y <;> simp_all [offset] <;> omega
  case input.step x =>
    have hx := move_lt x
    simp_all [offset] <;> omega
  case input.state x y =>
    have hx := move_lt x
    simp_all [offset] <;> omega
  case input.write x y =>
    have hx := move_lt x
    have hy := (symbolIndex y).isLt
    simp_all [offset] <;> omega
  case input.input x y =>
    congr 1
    apply move_inj
    simp [offset] at e
    exact e
  case input.head x y =>
    have hx := move_lt x
    have hy := move_lt y
    simp_all [offset] <;> omega
  case head.halt x y =>
    have hx := move_lt x
    cases y <;> simp_all [offset] <;> omega
  case head.step x =>
    have hx := move_lt x
    simp_all [offset] <;> omega
  case head.state x y =>
    have hx := move_lt x
    simp_all [offset] <;> omega
  case head.write x y =>
    have hx := move_lt x
    have hy := (symbolIndex y).isLt
    simp_all [offset] <;> omega
  case head.input x y =>
    have hx := move_lt x
    have hy := move_lt y
    simp_all [offset] <;> omega
  case head.head x y =>
    congr 1
    apply move_inj
    simp [offset] at e
    exact e

theorem id_range {q : Nat} (base : Nat) (f : Field q) :
    base≤id base f ∧ id base f<base+width q := by
  have := offset_lt f
  unfold id
  omega

def lookupFormula (q aux base : Nat) : Formula :=
  (groups q).flatMap fun f =>
    (List.finRange (SynthesisTable.actionCount q)).flatMap fun i =>
      Clauses.implies [⟨actionId aux i,true⟩] ⟨id base f,decide (f∈fields (decode i))⟩

def FieldMatches {q : Nat} (a : Assignment) (base : Nat) (i : Index q) : Prop :=
  ∀ f : Field q, a (id base f)=decide (f∈fields (decode i))

theorem lookup_correct {q aux base : Nat} {a : Assignment} {i : Index q}
    (hi : Selected a (actionId aux) i) :
    Model a (lookupFormula q aux base) ↔ FieldMatches a base i := by
  simp only [lookupFormula,model_flatMap,Clauses.implies_correct,Clauses.all_single]
  constructor
  · intro h f
    exact h f (GroupedUpdate.mem_groups f) i (by simp) ((Clauses.selected_true hi).mpr rfl)
  · intro h f _ j _ hj
    have eq := (Clauses.selected_true hi).mp hj
    subst j
    exact h f

def guard {q : Nat} (B old base : Nat) (f : Field q) : List Literal :=
  [StepCNF.positive old (.result (symbolIndex none) : Slot q B),⟨id base f,true⟩]

theorem guard_correct {q B old base : Nat} {a : Assignment} {s : Snapshot q B} {i : Index q}
    (hs : Matches a old s) (hm : FieldMatches a base i) (f : Field q) :
    All a (guard B old base f) ↔ s.result=none ∧ f∈fields (decode i) := by
  have e : Holds a ⟨id base f,true⟩ ↔ f∈fields (decode i) := by
    unfold Holds
    rw [hm f]
    simp
  simp [guard,Clauses.All,StepCNF.positive_correct hs,RowCNF.bitAt,e]
  intro _
  exact ⟨fun h => (StepCNF.symbolIndex_inj h).symm,fun h => congrArg symbolIndex h.symm⟩

def groupedRunning (q B old next base : Nat) : Formula :=
  (groups q).flatMap fun f => fieldFormula B (guard B old base f) old next f

theorem grouped_equivalent {q B aux old next base : Nat} {a : Assignment} {s u : Snapshot q B}
    {i : Index q} (hs : Matches a old s) (hu : Matches a next u)
    (hi : Selected a (actionId aux) i) (hm : FieldMatches a base i) :
    Model a (groupedRunning q B old next base) ↔
      Model a (GroupedUpdate.groupedRunning q B aux old next) := by
  simp only [groupedRunning,GroupedUpdate.groupedRunning,model_flatMap]
  constructor <;> intro h f hf
  · apply (GroupedUpdate.field_correct hs hu _ f).mpr
    intro hg
    exact (GroupedUpdate.field_correct hs hu _ f).mp (h f hf)
      ((guard_correct hs hm f).mpr ((GroupedUpdate.guard_correct hs hi f).mp hg))
  · apply (GroupedUpdate.field_correct hs hu _ f).mpr
    intro hg
    exact (GroupedUpdate.field_correct hs hu _ f).mp (h f hf)
      ((GroupedUpdate.guard_correct hs hi f).mpr ((guard_correct hs hm f).mp hg))

def updates (q B old next base : Nat) : Formula :=
  FastUpdate.haltedFormula q B old next false ++ FastUpdate.haltedFormula q B old next true ++
    groupedRunning q B old next base

def formula (q B aux tableBase old next xb fieldBase : Nat) : Formula :=
  FastRead.formula q B aux old xb tableBase ++ lookupFormula q aux fieldBase ++
    updates q B old next fieldBase

theorem formula_correct {q B aux tableBase old next xb fieldBase : Nat} {a : Assignment}
    {s u : Snapshot q B} {t : Table q} {x w : Row B}
    (hq : 0<q) (hs : Matches a old s) (hu : Matches a next u)
    (hx : TapeCNF.TapeMatches a xb x) (ht : SynthesisTable.Matches a tableBase t) :
    Model a (formula q B aux tableBase old next xb fieldBase) ↔
      Selected a (FastRead.inputId aux) (symbolIndex (x s.frame.input)) ∧
      Selected a (FastRead.workId aux) (symbolIndex (s.frame.work s.frame.head)) ∧
      Selected a (actionId aux) (selected t x s) ∧
      FieldMatches a fieldBase (selected t x s) ∧
      tick (TrialNormal.machine hq (SynthesisTable.program t)) x w s=some u := by
  simp only [formula,model_append,FastRead.formula_correct hs hx ht]
  have eq (ha : Selected a (actionId aux) (selected t x s))
      (hm : FieldMatches a fieldBase (selected t x s)) :
      Model a (updates q B old next fieldBase) ↔
        tick (TrialNormal.machine hq (SynthesisTable.program t)) x w s=some u := by
    have eq' : Model a (updates q B old next fieldBase) ↔ Model a (GroupedUpdate.updates q B aux old next) := by
      simp only [updates,GroupedUpdate.updates,model_append,grouped_equivalent hs hu ha hm]
    exact eq'.trans ((GroupedUpdate.updates_equivalent hs hu ha).trans (FastUpdate.updates_correct hq hs hu ha))
  constructor
  · rintro ⟨⟨⟨hi,hw,ha⟩,hl⟩,hu'⟩
    have hm := (lookup_correct ha).mp hl
    exact ⟨hi,hw,ha,hm,(eq ha hm).mp hu'⟩
  · rintro ⟨hi,hw,ha,hm,hu'⟩
    exact ⟨⟨⟨hi,hw,ha⟩,(lookup_correct ha).mpr hm⟩,(eq ha hm).mpr hu'⟩

noncomputable def encode {q : Nat} (base : Nat) (i : Index q) (a : Assignment) : Assignment := by
  classical
  exact fun v => if h : ∃ f : Field q, id base f=v then decide (Classical.choose h ∈ fields (decode i)) else a v

theorem encode_matches {q : Nat} (base : Nat) (i : Index q) (a : Assignment) :
    FieldMatches (encode base i a) base i := by
  intro f
  unfold encode
  have h : ∃ g : Field q, id base g=id base f := ⟨f,rfl⟩
  rw [dite_eq_left h]
  have e := Classical.choose_spec h
  unfold id at e
  have eq : Classical.choose h=f := offset_inj (Nat.add_left_cancel e)
  simp only [eq]

theorem encode_outside {q : Nat} (base : Nat) (i : Index q) (a : Assignment) (v : Nat)
    (h : v<base ∨ base+width q≤v) : encode base i a v=a v := by
  unfold encode
  apply dite_eq_right
  rintro ⟨f,rfl⟩
  have r := id_range base f
  omega

theorem groups_length (q : Nat) : (groups q).length=width q := by
  simp [groups,Control.symbols,Control.moves,width]

theorem lookup_count (q aux base : Nat) :
    (lookupFormula q aux base).length=width q*SynthesisTable.actionCount q := by
  unfold lookupFormula
  rw [StepCNF.flatMap_length_const _ _ (SynthesisTable.actionCount q)]
  · rw [groups_length]
  · intro f _
    rw [StepCNF.flatMap_length_const _ _ 1 (by intro i _; rfl)]
    simp

theorem field_length_irrel {q : Nat} (B old next : Nat) (f : Field q) (g h : List Literal) :
    (fieldFormula B g old next f).length=(fieldFormula B h old next f).length := by
  cases f with
  | step => rw [GroupedUpdate.field_count_step,GroupedUpdate.field_count_step]
  | state st => rw [GroupedUpdate.field_count_state,GroupedUpdate.field_count_state]
  | write b => rw [GroupedUpdate.field_count_write,GroupedUpdate.field_count_write]
  | input d => simp only [fieldFormula,FastUpdate.move_count]
  | head d => simp only [fieldFormula,FastUpdate.move_count]
  | halt b =>
    simp only [fieldFormula,SymbolicStep.guarded,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro z _
    unfold StepCNF.slotFormula
    cases StepCNF.haltUpdate b z <;> rfl

theorem grouped_length (q B aux old next base : Nat) :
    (groupedRunning q B old next base).length=(GroupedUpdate.groupedRunning q B aux old next).length := by
  simp only [groupedRunning,GroupedUpdate.groupedRunning,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro f _
  exact field_length_irrel _ _ _ _ _ _

theorem updates_length (q B aux old next base : Nat) :
    (updates q B old next base).length=(GroupedUpdate.updates q B aux old next).length := by
  simp only [updates,GroupedUpdate.updates,List.length_append,grouped_length (aux:=aux)]

theorem clause_bound (q B aux tableBase old next xb fieldBase : Nat) :
    (formula q B aux tableBase old next xb fieldBase).length≤
      GroupedUpdate.clauseBound q B+width q*SynthesisTable.actionCount q := by
  have h := GroupedUpdate.clause_bound q B aux tableBase old next xb
  simp only [GroupedUpdate.formula,List.length_append] at h
  simp only [formula,List.length_append,lookup_count,updates_length q B aux]
  omega

end PvsNP.FieldBits
