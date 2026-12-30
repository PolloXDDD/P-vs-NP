import PvsNP.SynthesisTable

/-!
An executable transition constraint with a shared unknown control table.
Its soundness and completeness are relative to the *same* selected table
on every edge, not to independently guessed transitions.
-/
set_option autoImplicit false
namespace PvsNP.SymbolicStep
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (All Holds model_flatMap)
open Window (Coord Row Snapshot tick shift)
open StepCNF (Case Choice Update slots guard slotFormula specification)
open SynthesisTable (Table Index tableId decode)
open RowCNF (Slot Matches symbolOf_index symbolIndex_of)

/-- Compile an update (or forbid a boundary failure) under any guard. -/
def guarded {q B : Nat} (g : List Literal) (old next : Nat)
    (u : Option (Slot q B → Update)) : Formula :=
  match u with
  | none => Clauses.forbid g
  | some f => (slots q B).flatMap (slotFormula g old next f)

theorem guarded_correct {q B : Nat} (a : Assignment) (g : List Literal)
    (old next : Nat) (u : Option (Slot q B → Update)) :
    Model a (guarded g old next u) ↔ (All a g →
      match u with
      | none => False
      | some f => ∀ z, a (RowCNF.id next z) = (f z).eval (a (RowCNF.id old z))) := by
  cases u with
  | none => exact Clauses.forbid_correct _ _
  | some f =>
    rw [guarded,model_flatMap]
    constructor
    · intro h hg z
      exact (StepCNF.slotFormula_correct _ _ _ _ _ _).mp (h z (StepCNF.mem_slots z)) hg
    · intro h z _
      exact (StepCNF.slotFormula_correct _ _ _ _ _ _).mpr (fun hg => h hg z)

/-- The update determined by a single reduced instruction. -/
def instructionUpdate {q B : Nat} (c : Choice q B)
    (i : Index q) : Option (Slot q B → Update) :=
  match decode i with
  | .halt b => some (StepCNF.haltUpdate b)
  | .step s b di dk => do
    let u ← shift di c.input
    let v ← shift .stay c.cert
    let h ← shift dk c.head
    pure (StepCNF.stepUpdate s u v h c.head b)

theorem instructionUpdate_spec {q B : Nat} (hq : 0<q)
    (t : Table q) (c : Choice q B) :
    instructionUpdate c (t c.state c.a c.d) =
      specification (TrialNormal.machine hq (SynthesisTable.program t)) (.running c) := by
  simp only [instructionUpdate,specification,TrialNormal.machine,SynthesisTable.program,symbolIndex_of]
  cases decode (t c.state c.a c.d) <;> rfl

def selector {q B : Nat} (base : Nat) (c : Choice q B) (i : Index q) : Literal :=
  ⟨tableId base c.state c.a c.d i,true⟩

def caseFormula {q B : Nat} (base old next xb wb : Nat) (c : Case q B) : Formula :=
  match c with
  | .halted b => guarded (q:=q) (B:=B) (guard old xb wb (.halted b : Case q B)) old next (some (fun _ => .copy))
  | .running r => (List.finRange (SynthesisTable.actionCount q)).flatMap (fun i =>
      guarded (guard old xb wb (.running r) ++ [selector base r i]) old next (instructionUpdate r i))

/-- Conditioning on the unique selected instruction removes all other
    alternatives. This holds even when the input guard is false. -/
theorem case_equivalent {q B base old next xb wb : Nat} {a : Assignment}
    {t : Table q} (hq : 0<q) (hm : SynthesisTable.Matches a base t)
    (c : Case q B) :
    Model a (caseFormula base old next xb wb c) ↔
      Model a (StepCNF.caseFormula (TrialNormal.machine hq (SynthesisTable.program t)) old next xb wb c) := by
  rw [StepCNF.caseFormula_correct]
  cases c with
  | halted b =>
    simpa only [caseFormula,specification] using
      (guarded_correct (q:=q) (B:=B) a (guard old xb wb (.halted b : Case q B)) old next (some (fun _ => .copy)))
  | running r =>
    rw [caseFormula,model_flatMap]
    constructor
    · intro h hg
      have hsel : Holds a (selector base r (t r.state r.a r.d)) :=
        (SynthesisTable.selected_action hm r.state r.a r.d _).mpr rfl
      have hguard : All a (guard old xb wb (.running r) ++ [selector base r (t r.state r.a r.d)]) :=
        (Clauses.all_append _ _ _).mpr ⟨hg,(Clauses.all_single _ _).mpr hsel⟩
      have hu := (guarded_correct _ _ _ _ _).mp (h _ (by simp)) hguard
      rw [instructionUpdate_spec hq t r] at hu
      cases he : specification (TrialNormal.machine hq (SynthesisTable.program t)) (.running r) <;> rw [he] at hu <;> exact hu
    · intro h i _
      apply (guarded_correct _ _ _ _ _).mpr
      intro hg
      obtain ⟨hbase,hsel⟩ := (Clauses.all_append _ _ _).mp hg
      have hs : Holds a (selector base r i) := (Clauses.all_single _ _).mp hsel
      have eq := (SynthesisTable.selected_action hm r.state r.a r.d i).mp hs
      subst i
      rw [instructionUpdate_spec hq t r]
      have hu := h hbase
      cases he : specification (TrialNormal.machine hq (SynthesisTable.program t)) (.running r) <;> rw [he] at hu <;> exact hu

def stepFormula (q B base old next xb wb : Nat) : Formula :=
  (StepCNF.choices q B).flatMap (caseFormula base old next xb wb)

/-- The symbolic program is exactly the ordinary step formula when its
    shared table is fixed. -/
theorem step_equivalent {q B base old next xb wb : Nat} {a : Assignment}
    {t : Table q} (hq : 0<q) (hm : SynthesisTable.Matches a base t) :
    Model a (stepFormula q B base old next xb wb) ↔
      Model a (StepCNF.stepFormula (TrialNormal.machine hq (SynthesisTable.program t)) B old next xb wb) := by
  rw [stepFormula,StepCNF.stepFormula,model_flatMap,model_flatMap]
  exact ⟨fun h c hc => (case_equivalent hq hm c).mp (h c hc),
    fun h c hc => (case_equivalent hq hm c).mpr (h c hc)⟩

theorem step_correct {q B base old next xb wb : Nat} {a : Assignment}
    {t : Table q} (hq : 0<q) (hm : SynthesisTable.Matches a base t)
    {x w : Row B} {s u : Snapshot q B}
    (hs : Matches a old s) (hu : Matches a next u)
    (hx : TapeCNF.TapeMatches a xb x) (hw : TapeCNF.TapeMatches a wb w) :
    Model a (stepFormula q B base old next xb wb) ↔
      tick (TrialNormal.machine hq (SynthesisTable.program t)) x w s = some u :=
  (step_equivalent hq hm).trans (StepCNF.step_correct _ hs hu hx hw)

end PvsNP.SymbolicStep
