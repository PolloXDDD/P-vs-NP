import PvsNP.FastRead

/-!
Factor state, head movement, tape writes and frame copies. Each head is
handled separately; each work cell uses only its own head-membership bit.
-/
set_option autoImplicit false
namespace PvsNP.FastUpdate
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (All Holds Selected model_flatMap)
open StepCNF (positive positive_correct Update slotFormula slots)
open RowCNF (Slot Matches bitAt W symbolIndex)
open Window (Coord Snapshot Row shift tick)
open SynthesisTable (Table Index decode)
open FastRead (actionId selected)

def moveFormula {B : Nat} (g : List Literal) (oldId nextId : Coord B → Nat) (d : Move) : Formula :=
  (List.finRange (W B)).flatMap fun i =>
    let h := g++[⟨oldId i,true⟩]
    match shift d i with
    | none => Clauses.forbid h
    | some j => Clauses.implies h ⟨nextId j,true⟩

theorem move_correct {B : Nat} {a : Assignment} {oldId nextId : Coord B → Nat}
    {i j : Coord B} (hi : Selected a oldId i) (hj : Selected a nextId j)
    (g : List Literal) (d : Move) :
    Model a (moveFormula g oldId nextId d) ↔ (All a g → shift d i=some j) := by
  rw [moveFormula,model_flatMap]
  constructor
  · intro h hg
    have hh : All a (g++[⟨oldId i,true⟩]) := (Clauses.all_append _ _ _).mpr
      ⟨hg,(Clauses.all_single _ _).mpr ((Clauses.selected_true hi).mpr rfl)⟩
    have h' := h i (by simp)
    cases e : shift d i with
    | none =>
      rw [e] at h'
      exact ((Clauses.forbid_correct _ _).mp h' hh).elim
    | some k =>
      rw [e] at h'
      exact congrArg some ((Clauses.selected_true hj).mp ((Clauses.implies_correct _ _ _).mp h' hh))
  · intro h k _
    have sub : All a (g++[⟨oldId k,true⟩]) → All a g ∧ k=i := by
      intro hg
      obtain ⟨hg,hk⟩ := (Clauses.all_append _ _ _).mp hg
      exact ⟨hg,(Clauses.selected_true hi).mp ((Clauses.all_single _ _).mp hk)⟩
    cases e : shift d k with
    | none =>
      apply (Clauses.forbid_correct _ _).mpr
      intro hg
      obtain ⟨hg,rfl⟩ := sub hg
      rw [h hg] at e
      contradiction
    | some z =>
      apply (Clauses.implies_correct _ _ _).mpr
      intro hg
      obtain ⟨hg,rfl⟩ := sub hg
      exact (Clauses.selected_true hj).mpr (Option.some.inj (e.symm.trans (h hg)))

def restSlot {q B : Nat} (g : List Literal) (old next : Nat) (st : Fin q)
    (b : Symbol) (z : Slot q B) : Formula :=
  match z with
  | .input _ | .head _ => []
  | .state s => slotFormula g old next (fun _ => .value (decide (s=st))) z
  | .result r => slotFormula g old next (fun _ => .value (decide (r=symbolIndex none))) z
  | .cert _ => slotFormula g old next (fun _ => .copy) z
  | .work i v =>
    let head := positive old (.head i : Slot q B)
    slotFormula (g++[head]) old next (fun _ => .value (decide (v=symbolIndex b))) z ++
    slotFormula (g++[Clauses.neg head]) old next (fun _ => .copy) z

def Rest {q B : Nat} (s u : Snapshot q B) (st : Fin q) (b : Symbol) : Prop :=
  ∀ z : Slot q B, match z with
    | .input _ | .head _ => True
    | _ => bitAt u z = (StepCNF.stepUpdate st s.frame.input s.frame.cert s.frame.head s.frame.head b z).eval (bitAt s z)

theorem restSlot_correct {q B old next : Nat} {a : Assignment} {s u : Snapshot q B}
    (hs : Matches a old s) (hu : Matches a next u)
    (g : List Literal) (st : Fin q) (b : Symbol) (z : Slot q B) :
    Model a (restSlot g old next st b z) ↔ (All a g →
      match z with
      | .input _ | .head _ => True
      | _ => bitAt u z = (StepCNF.stepUpdate st s.frame.input s.frame.cert s.frame.head s.frame.head b z).eval (bitAt s z)) := by
  cases z with
  | input i => simp [restSlot,Model]
  | head i => simp [restSlot,Model]
  | state i =>
    rw [restSlot,StepCNF.slotFormula_correct,hu,hs]
    rfl
  | result i =>
    rw [restSlot,StepCNF.slotFormula_correct,hu,hs]
    rfl
  | cert i =>
    rw [restSlot,StepCNF.slotFormula_correct,hu,hs]
    simp [StepCNF.stepUpdate,Update.eval,bitAt]
  | work i v =>
    simp only [restSlot,model_append,StepCNF.slotFormula_correct,
      Clauses.all_append,Clauses.all_single,positive_correct hs,Clauses.holds_neg,
      StepCNF.stepUpdate,bitAt,decide_eq_true_eq,Update.eval]
    rw [hu (.work i v),hs (.work i v)]
    by_cases eq : i=s.frame.head <;> simp [eq,bitAt]

def restFormula {q B : Nat} (g : List Literal) (old next : Nat) (st : Fin q) (b : Symbol) : Formula :=
  (slots q B).flatMap (restSlot g old next st b)

theorem rest_correct {q B old next : Nat} {a : Assignment} {s u : Snapshot q B}
    (hs : Matches a old s) (hu : Matches a next u)
    (g : List Literal) (st : Fin q) (b : Symbol) :
    Model a (restFormula (B:=B) g old next st b) ↔ (All a g → Rest s u st b) := by
  rw [restFormula,model_flatMap]
  constructor
  · intro h hg z
    exact (restSlot_correct hs hu g st b z).mp (h z (StepCNF.mem_slots z)) hg
  · intro h z _
    exact (restSlot_correct hs hu g st b z).mpr (fun hg => h hg z)

def runningFormula {q : Nat} (B : Nat) (g : List Literal) (old next : Nat) (i : Index q) : Formula :=
  match decode i with
  | .halt b => SymbolicStep.guarded (q:=q) (B:=B) g old next (some (StepCNF.haltUpdate b))
  | .step st b di dk =>
    moveFormula (B:=B) g (fun j => RowCNF.id old (.input j : Slot q B))
      (fun j => RowCNF.id next (.input j : Slot q B)) di ++
    moveFormula (B:=B) g (fun j => RowCNF.id old (.head j : Slot q B))
      (fun j => RowCNF.id next (.head j : Slot q B)) dk ++
    restFormula (B:=B) g old next st b

theorem shift_stay {B : Nat} (i : Coord B) : shift .stay i=some i := by
  simp [shift,Move.apply,Window.pos_inside]

/-- The factored instruction equals its full per-bit update on valid rows. -/
theorem running_correct {q B old next : Nat} {a : Assignment} {s u : Snapshot q B}
    (hs : Matches a old s) (hu : Matches a next u)
    (g : List Literal) (i : Index q) (x w : Row B) :
    Model a (runningFormula B g old next i) ↔
      (All a g → match SymbolicStep.instructionUpdate
        ⟨s.frame.state,s.frame.input,s.frame.cert,s.frame.head,symbolIndex (x s.frame.input),
          symbolIndex (w s.frame.cert),symbolIndex (s.frame.work s.frame.head)⟩ i with
        | none => False
        | some f => ∀ z, bitAt u z=(f z).eval (bitAt s z)) := by
  cases e : decode i with
  | halt b =>
    simp only [runningFormula,SymbolicStep.instructionUpdate,e,SymbolicStep.guarded_correct]
    constructor <;> intro h hg z
    · rw [←hu z,←hs z]; exact h hg z
    · rw [hu z,hs z]; exact h hg z
  | step st b di dk =>
    simp only [runningFormula,e,model_append,rest_correct hs hu,
      move_correct (fun j => hs (.input j)) (fun j => hu (.input j)),
      move_correct (fun j => hs (.head j)) (fun j => hu (.head j)),
      SymbolicStep.instructionUpdate,shift_stay]
    constructor
    · rintro ⟨⟨hi,hk⟩,hr⟩ hg
      rw [hi hg,hk hg]
      intro z
      have rest := hr hg z
      cases z <;> simp [StepCNF.stepUpdate,Update.eval,bitAt] at rest ⊢ <;> assumption
    · intro h
      have result (hg : All a g) :
          shift di s.frame.input=some u.frame.input ∧ shift dk s.frame.head=some u.frame.head ∧ Rest s u st b := by
        have out := h hg
        cases hi : shift di s.frame.input with
        | none => simp [hi] at out
        | some l =>
          cases hk : shift dk s.frame.head with
          | none => simp [hi,hk] at out
          | some r =>
            simp only [hi,hk,Option.pure_def] at out
            have eqi : l=u.frame.input := by
              have hbit := out (.input l)
              simpa [bitAt,StepCNF.stepUpdate,Update.eval] using hbit
            have eqk : r=u.frame.head := by
              have hbit := out (.head r)
              simpa [bitAt,StepCNF.stepUpdate,Update.eval] using hbit
            refine ⟨congrArg some eqi,congrArg some eqk,?_⟩
            intro z
            have hz := out z
            cases z <;> simp [StepCNF.stepUpdate,Update.eval,bitAt] at hz ⊢ <;> assumption
      exact ⟨⟨fun hg => (result hg).1,fun hg => (result hg).2.1⟩,fun hg => (result hg).2.2⟩

def haltedFormula (q B old next : Nat) (b : Bool) : Formula :=
  SymbolicStep.guarded (q:=q) (B:=B)
    [positive old (.result (symbolIndex (some b)) : Slot q B)] old next (some (fun _ => .copy))

def runGuard {q : Nat} (B aux old : Nat) (i : Index q) : List Literal :=
  [positive old (.result (symbolIndex none) : Slot q B),⟨actionId aux i,true⟩]

def updates (q B aux old next : Nat) : Formula :=
  haltedFormula q B old next false ++ haltedFormula q B old next true ++
    (List.finRange (SynthesisTable.actionCount q)).flatMap fun i =>
      runningFormula B (runGuard B aux old i) old next i

theorem halt_guard {q B old : Nat} {a : Assignment} {s : Snapshot q B}
    (hs : Matches a old s) (b : Bool) :
    All a [positive old (.result (symbolIndex (some b)) : Slot q B)] ↔ s.result=some b := by
  rw [Clauses.all_single,positive_correct hs]
  simp only [bitAt,decide_eq_true_eq]
  exact ⟨fun h => (StepCNF.symbolIndex_inj h).symm,fun h => congrArg symbolIndex h.symm⟩

theorem run_guard {q B aux old : Nat} {a : Assignment} {s : Snapshot q B}
    (hs : Matches a old s) {i j : Index q} (hj : Selected a (actionId aux) j) :
    All a (runGuard B aux old i) ↔ s.result=none ∧ i=j := by
  simp [runGuard,Clauses.All,positive_correct hs,bitAt]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(StepCNF.symbolIndex_inj h).symm,(Clauses.selected_true hj).mp k⟩
  · rintro ⟨he,rfl⟩
    exact ⟨congrArg symbolIndex he.symm,(Clauses.selected_true hj).mpr rfl⟩

theorem halted_correct {q B old next : Nat} {a : Assignment} {s u : Snapshot q B}
    (hs : Matches a old s) (hu : Matches a next u) (b : Bool) :
    Model a (haltedFormula q B old next b) ↔ (s.result=some b → bitAt u=bitAt s) := by
  rw [haltedFormula,SymbolicStep.guarded_correct,halt_guard hs]
  constructor
  · intro h hb
    funext z
    rw [←hu z,←hs z]; exact h hb z
  · intro h hb z
    rw [hu z,hs z,congrFun (h hb)]
    rfl

theorem updates_correct {q B aux old next : Nat} {a : Assignment} {s u : Snapshot q B}
    {t : Table q} {x w : Row B} (hq : 0<q) (hs : Matches a old s) (hu : Matches a next u)
    (ha : Selected a (actionId aux) (selected t x s)) :
    Model a (updates q B aux old next) ↔
      tick (TrialNormal.machine hq (SynthesisTable.program t)) x w s=some u := by
  let m := TrialNormal.machine hq (SynthesisTable.program t)
  have spec := StepCNF.tick_specification m x w s
  have eqTick :
      tick m x w s=some u ↔
        match StepCNF.specification m (StepCNF.actual x w s) with
        | none => False
        | some f => ∀ z, bitAt u z=(f z).eval (bitAt s z) := by
    cases e : StepCNF.specification m (StepCNF.actual x w s) with
    | none =>
      rw [e] at spec
      cases h : tick m x w s <;> simp [h] at spec ⊢
    | some f =>
      rw [e] at spec
      cases h : tick m x w s with
      | none => simp [h] at spec
      | some v =>
        rw [h] at spec
        have bits := Option.some.inj spec
        constructor
        · intro hv z
          have eq := Option.some.inj hv
          subst u
          exact congrFun bits z
        · intro hu'
          apply congrArg some
          apply StepCNF.bitAt_inj
          funext z
          rw [congrFun bits,hu']
  change Model a (updates q B aux old next) ↔ tick m x w s=some u
  rw [eqTick,updates,model_append,model_append,halted_correct hs hu,halted_correct hs hu,model_flatMap]
  cases hr : s.result with
  | some b =>
    simp only [StepCNF.actual,hr,StepCNF.specification]
    constructor
    · rintro ⟨⟨hf,ht⟩,_⟩ z
      cases b
      · exact congrFun (hf rfl) z
      · exact congrFun (ht rfl) z
    · intro h
      have bits : bitAt u=bitAt s := funext h
      refine ⟨⟨fun _ => bits,fun _ => bits⟩,?_⟩
      intro i _
      apply (running_correct hs hu _ i x w).mpr
      intro hg
      have bad := (run_guard hs ha).mp hg
      rw [hr] at bad
      have hf : False := by cases bad.1
      exact hf.elim
  | none =>
    simp only [StepCNF.actual,hr]
    let c : StepCNF.Choice q B := ⟨s.frame.state,s.frame.input,s.frame.cert,s.frame.head,
      symbolIndex (x s.frame.input),symbolIndex (w s.frame.cert),symbolIndex (s.frame.work s.frame.head)⟩
    have e := SymbolicStep.instructionUpdate_spec hq t c
    change SymbolicStep.instructionUpdate c (selected t x s) = StepCNF.specification m (.running c) at e
    change _ ↔ match StepCNF.specification m (.running c) with
      | none => False
      | some f => ∀ z, bitAt u z=(f z).eval (bitAt s z)
    rw [←e]
    constructor
    · rintro ⟨_,h⟩
      have yes := (running_correct hs hu _ _ x w).mp (h _ (by simp)) ((run_guard hs ha).mpr ⟨hr,rfl⟩)
      cases he : SymbolicStep.instructionUpdate c (selected t x s) <;> simp only [c] at he <;> rw [he] at yes <;> exact yes
    · intro h
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro bad; contradiction
      · intro bad; contradiction
      · intro i _
        apply (running_correct hs hu _ i x w).mpr
        intro hg
        have eq := ((run_guard hs ha).mp hg).2
        subst i
        cases he : SymbolicStep.instructionUpdate c (selected t x s) <;> rw [he] at h <;> exact h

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
    exact ⟨hi,hw,ha,(updates_correct hq hs hu ha).mp h⟩
  · rintro ⟨hi,hw,ha,h⟩
    exact ⟨⟨hi,hw,ha⟩,(updates_correct hq hs hu ha).mpr h⟩

/-- Fresh auxiliary variables suffice: the existing tape, rows and table
    can be preserved exactly. This implication does not require any
    constraint on the unused certificate head. -/
theorem extend_step {q B aux base old next xb : Nat} {a : Assignment} {s u : Snapshot q B}
    {t : Table q} {x w : Row B} (hq : 0<q) (hs : Matches a old s) (hu : Matches a next u)
    (hx : TapeCNF.TapeMatches a xb x) (ht : SynthesisTable.Matches a base t)
    (room₁ : base+SynthesisTable.width q≤aux) (room₂ : old+RowCNF.width q B≤aux)
    (room₃ : next+RowCNF.width q B≤aux) (room₄ : xb+TapeCNF.tapeWidth B≤aux)
    (h : tick (TrialNormal.machine hq (SynthesisTable.program t)) x w s=some u) :
    ∃ a' : Assignment, (∀ v, v<aux ∨ aux+FastRead.width q≤v → a' v=a v) ∧
      Model a' (formula q B aux base old next xb) := by
  let a' := FastRead.encode aux t x s a
  have pre (v : Nat) (hv : v<aux) : a' v=a v := FastRead.encode_outside _ _ _ _ _ _ (.inl hv)
  have hs' : Matches a' old s := fun z =>
    (pre _ (Nat.lt_of_lt_of_le (RowCNF.id_bounds old z).2 room₂)).trans (hs z)
  have hu' : Matches a' next u := fun z =>
    (pre _ (Nat.lt_of_lt_of_le (RowCNF.id_bounds next z).2 room₃)).trans (hu z)
  have hx' : TapeCNF.TapeMatches a' xb x := fun j k =>
    (pre _ (Nat.lt_of_lt_of_le (TapeCNF.tapeId_bounds xb j k).2 room₄)).trans (hx j k)
  have ht' : SynthesisTable.Matches a' base t := fun st j k i =>
    (pre _ (Nat.lt_of_lt_of_le (SynthesisTable.id_bounds base st j k i).2 room₁)).trans (ht st j k i)
  exact ⟨a',FastRead.encode_outside _ _ _ _ _,(formula_correct hq hs' hu' hx' ht').mpr
    ⟨FastRead.encode_input _ _ _ _ _,FastRead.encode_work _ _ _ _ _,
      FastRead.encode_action _ _ _ _ _,h⟩⟩

theorem move_count {B : Nat} (g : List Literal) (oldId nextId : Coord B → Nat) (d : Move) :
    (moveFormula g oldId nextId d).length=W B := by
  unfold moveFormula
  rw [StepCNF.flatMap_length_const _ _ 1 (by intro i _; cases shift d i <;> rfl)]
  simp

theorem restSlot_bound {q B : Nat} (g : List Literal) (old next : Nat) (st : Fin q)
    (b : Symbol) (z : Slot q B) : (restSlot g old next st b z).length≤3 := by
  cases z <;> simp [restSlot,slotFormula,Clauses.implies,Clauses.copy]

theorem rest_bound {q B : Nat} (g : List Literal) (old next : Nat) (st : Fin q)
    (b : Symbol) : (restFormula (B:=B) g old next st b).length≤3*RowCNF.width q B := by
  unfold restFormula
  have h := StepCNF.flatMap_length_le (slots q B) (restSlot g old next st b) 3
    (fun z _ => restSlot_bound _ _ _ _ _ z)
  rw [StepCNF.slots_length] at h
  simpa [Nat.mul_comm] using h

theorem guarded_some_bound {q B : Nat} (g : List Literal) (old next : Nat) (f : Slot q B → Update) :
    (SymbolicStep.guarded g old next (some f)).length≤2*RowCNF.width q B := by
  unfold SymbolicStep.guarded
  have h := StepCNF.flatMap_length_le (slots q B) (slotFormula g old next f) 2
    (fun z _ => StepCNF.slotFormula_length _ _ _ _ _)
  rw [StepCNF.slots_length] at h
  simpa [Nat.mul_comm] using h

theorem running_bound {q : Nat} (B : Nat) (g : List Literal) (old next : Nat) (i : Index q) :
    (runningFormula B g old next i).length≤2*W B+3*RowCNF.width q B := by
  unfold runningFormula
  cases e : decode i with
  | halt b =>
    change (SymbolicStep.guarded (q:=q) (B:=B) g old next (some (StepCNF.haltUpdate b))).length ≤ _
    have h := guarded_some_bound (q:=q) (B:=B) g old next (StepCNF.haltUpdate b)
    omega
  | step st b di dk =>
    simp only [List.length_append,move_count]
    have h := rest_bound (B:=B) g old next st b
    omega

theorem updates_bound (q B aux old next : Nat) :
    (updates q B aux old next).length ≤
      4*RowCNF.width q B+SynthesisTable.actionCount q*(2*W B+3*RowCNF.width q B) := by
  have h₁ := guarded_some_bound (q:=q) (B:=B)
    [positive old (.result (symbolIndex (some false)) : Slot q B)] old next (fun _ => .copy)
  have h₂ := guarded_some_bound (q:=q) (B:=B)
    [positive old (.result (symbolIndex (some true)) : Slot q B)] old next (fun _ => .copy)
  have h₃ := StepCNF.flatMap_length_le (List.finRange (SynthesisTable.actionCount q))
    (fun i => runningFormula B (runGuard B aux old i) old next i)
    (2*W B+3*RowCNF.width q B) (fun i _ => running_bound _ _ _ _ i)
  simp only [List.length_finRange] at h₃
  simp only [updates,List.length_append,haltedFormula]
  exact Nat.add_le_add (by omega) h₃

def clauseBound (q B : Nat) : Nat :=
  21+SynthesisTable.actionCount q*SynthesisTable.actionCount q+6*W B+
    9*q*SynthesisTable.actionCount q+4*RowCNF.width q B+
    SynthesisTable.actionCount q*(2*W B+3*RowCNF.width q B)

theorem clause_bound (q B aux base old next xb : Nat) :
    (formula q B aux base old next xb).length≤clauseBound q B := by
  have h := updates_bound q B aux old next
  simp only [formula,FastRead.formula,List.length_append,FastRead.input_count,FastRead.work_count,
    FastRead.lookup_count,Clauses.oneHot_clauses,clauseBound]
  omega

end PvsNP.FastUpdate
