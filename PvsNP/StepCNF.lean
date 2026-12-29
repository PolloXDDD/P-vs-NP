import PvsNP.TapeCNF

/-!
A polynomial enumeration of local transition cases, followed by guarded
Boolean writes and guarded frame copies. No entire tape is enumerated.
-/
set_option autoImplicit false
namespace PvsNP.StepCNF
open CNF
open CircuitCNF (Assignment Model)
open Clauses (All Holds model_flatMap)
open Window (Coord Row Snapshot Frame tick shift)
open RowCNF (Slot W width Matches bitAt symbolIndex symbolOf symbolOf_index symbolIndex_of)
open TapeCNF (TapeMatches tapeId)

def slots (q B : Nat) : List (Slot q B) :=
  (List.finRange q).map Slot.state ++
  (List.finRange (W B)).map Slot.input ++
  (List.finRange (W B)).map Slot.cert ++
  (List.finRange (W B)).map Slot.head ++
  (List.finRange (W B)).flatMap (fun i => (List.finRange 3).map (Slot.work i)) ++
  (List.finRange 3).map Slot.result

theorem mem_slots {q B : Nat} (s : Slot q B) : s ∈ slots q B := by
  cases s <;> simp [slots]

theorem flatMap_length_const {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [h x (by simp),ih (fun x hx => h x (by simp [hx]))]
    omega

theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have hx := h x (by simp)
    have hy := ih (fun x hx => h x (by simp [hx]))
    omega

theorem slots_length (q B : Nat) : (slots q B).length = width q B := by
  have h := flatMap_length_const (List.finRange (W B))
    (fun i => (List.finRange 3).map (Slot.work (q:=q) i)) 3 (fun _ _ => by simp)
  simp only [slots,List.length_append,List.length_map,List.length_finRange,h,width]
  simp only [List.length_finRange] at *
  omega

/-- The case contains only the state, head positions and symbols that the
    original transition table reads, never the complete work tape. -/
structure Choice (q B : Nat) where
  state : Fin q
  input : Coord B
  cert : Coord B
  head : Coord B
  a : Fin 3
  w : Fin 3
  d : Fin 3
  deriving DecidableEq

inductive Case (q B : Nat) where
  | halted (b : Bool)
  | running (c : Choice q B)
  deriving DecidableEq

def choices (q B : Nat) : List (Case q B) :=
  [.halted false,.halted true] ++
    (List.finRange q).flatMap (fun s =>
      (List.finRange (W B)).flatMap (fun i =>
        (List.finRange (W B)).flatMap (fun j =>
          (List.finRange (W B)).flatMap (fun k =>
            (List.finRange 3).flatMap (fun a =>
              (List.finRange 3).flatMap (fun w =>
                (List.finRange 3).map (fun d => .running ⟨s,i,j,k,a,w,d⟩)))))))

theorem mem_choices {q B : Nat} (c : Case q B) : c ∈ choices q B := by
  cases c with
  | halted b => cases b <;> simp [choices]
  | running c =>
    rcases c with ⟨s,i,j,k,a,w,d⟩
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨s,by simp,List.mem_flatMap.mpr ⟨i,by simp,
      List.mem_flatMap.mpr ⟨j,by simp,List.mem_flatMap.mpr ⟨k,by simp,
      List.mem_flatMap.mpr ⟨a,by simp,List.mem_flatMap.mpr ⟨w,by simp,
      List.mem_map.mpr ⟨d,by simp,rfl⟩⟩⟩⟩⟩⟩⟩

def actual {q B : Nat} (x w : Row B) (s : Snapshot q B) : Case q B :=
  match s.result with
  | some b => .halted b
  | none => .running ⟨s.frame.state,s.frame.input,s.frame.cert,s.frame.head,
      symbolIndex (x s.frame.input),symbolIndex (w s.frame.cert),symbolIndex (s.frame.work s.frame.head)⟩

def positive {q B : Nat} (base : Nat) (s : Slot q B) : Literal :=
  ⟨RowCNF.id base s,true⟩

def guard {q B : Nat} (old xb wb : Nat) : Case q B → List Literal
  | .halted b => [positive old (.result (symbolIndex (some b)) : Slot q B)]
  | .running c =>
    [positive old (.result (symbolIndex none) : Slot q B),positive old (.state c.state : Slot q B),
      positive old (.input c.input : Slot q B),positive old (.cert c.cert : Slot q B),
      positive old (.head c.head : Slot q B),⟨tapeId xb c.input c.a,true⟩,
      ⟨tapeId wb c.cert c.w,true⟩,positive old (.work c.head c.d : Slot q B)]

theorem positive_correct {q B old : Nat} {a : Assignment} {s : Snapshot q B}
    (hs : Matches a old s) (z : Slot q B) :
    Holds a (positive old z) ↔ bitAt s z = true := by
  simp only [Holds,positive]
  rw [hs z]

theorem tape_positive {B base : Nat} {a : Assignment} {x : Row B}
    (hx : TapeMatches a base x) (i : Coord B) (z : Fin 3) :
    Holds a ⟨tapeId base i z,true⟩ ↔ z = symbolIndex (x i) :=
  Clauses.selected_true (hx i)

theorem symbolIndex_inj {x y : Symbol} (h : symbolIndex x = symbolIndex y) : x=y := by
  have := congrArg symbolOf h
  simpa using this

theorem guard_correct {q B old xb wb : Nat} {a : Assignment} {s : Snapshot q B}
    {x w : Row B} (hs : Matches a old s) (hx : TapeMatches a xb x) (hw : TapeMatches a wb w)
    (c : Case q B) : All a (guard old xb wb c) ↔ c = actual x w s := by
  cases c with
  | halted b =>
    rw [guard,Clauses.all_single,positive_correct hs]
    simp only [bitAt,decide_eq_true_eq]
    constructor
    · intro h
      have eq := symbolIndex_inj h
      simp [actual,← eq]
    · intro h
      cases hr : s.result with
      | none => simp [actual,hr] at h
      | some b' =>
        have hbb : b=b' := by simpa [actual,hr] using h
        simp [hbb]
  | running c =>
    rcases c with ⟨st,i,j,k,ai,wi,di⟩
    have equiv : All a (guard old xb wb (.running ⟨st,i,j,k,ai,wi,di⟩ : Case q B)) ↔
        s.result=none ∧ st=s.frame.state ∧ i=s.frame.input ∧ j=s.frame.cert ∧
        k=s.frame.head ∧ ai=symbolIndex (x i) ∧ wi=symbolIndex (w j) ∧ di=symbolIndex (s.frame.work k) := by
      simp only [guard,All,List.mem_cons,List.not_mem_nil,forall_eq_or_imp,false_implies,
        positive_correct hs,tape_positive hx,tape_positive hw,bitAt,decide_eq_true_eq]
      simp
      intro _ _ _ _ _ _ _
      exact ⟨fun h => (symbolIndex_inj h).symm,fun h => congrArg symbolIndex h.symm⟩
    rw [equiv]
    constructor
    · rintro ⟨hr,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      simp [actual,hr]
    · intro hc
      cases hr : s.result with
      | some b => simp [actual,hr] at hc
      | none =>
        simp [actual,hr] at hc
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hc
        simp

/-- For each destination bit either copy the corresponding old bit or
    write a constant. The only mutable tape block is the written cell. -/
inductive Update where
  | copy
  | value (b : Bool)

def Update.eval (old : Bool) : Update → Bool
  | .copy => old
  | .value b => b

def haltUpdate {q B : Nat} (b : Bool) : Slot q B → Update
  | .result z => .value (decide (z=symbolIndex (some b)))
  | _ => .copy

def stepUpdate {q B : Nat} (s : Fin q) (i j k oldHead : Coord B) (b : Symbol) : Slot q B → Update
  | .state z => .value (decide (z=s))
  | .input z => .value (decide (z=i))
  | .cert z => .value (decide (z=j))
  | .head z => .value (decide (z=k))
  | .work z sym =>
    if z=oldHead then .value (decide (sym=symbolIndex b)) else .copy
  | .result z => .value (decide (z=symbolIndex none))

def specification (m : Machine) {B : Nat} : Case m.q B → Option (Slot m.q B → Update)
  | .halted _ => some (fun _ => .copy)
  | .running c =>
    match m.transition c.state (symbolOf c.a) (symbolOf c.w) (symbolOf c.d) with
    | .halt b => some (haltUpdate b)
    | .step s b i j k => do
      let u ← shift i c.input
      let v ← shift j c.cert
      let h ← shift k c.head
      pure (stepUpdate s u v h c.head b)

/-- The selected case describes exactly the real local transition's
    destination bits. A boundary failure is represented by none. -/
theorem tick_specification (m : Machine) {B : Nat} (x w : Row B) (s : Snapshot m.q B) :
    (tick m x w s).map bitAt =
      (specification m (actual x w s)).map (fun f z => (f z).eval (bitAt s z)) := by
  cases hr : s.result with
  | some b => simp [tick,actual,specification,hr,Update.eval]
  | none =>
    simp only [tick,actual,specification,hr,symbolOf_index]
    cases ht : m.transition s.frame.state (x s.frame.input) (w s.frame.cert) (s.frame.work s.frame.head) with
    | halt b =>
      apply congrArg some
      funext z
      cases z <;> rfl
    | step u b i j k =>
      unfold Window.Frame.advance
      cases hi : shift i s.frame.input <;> simp [hi]
      rename_i i'
      cases hj : shift j s.frame.cert <;> simp
      rename_i j'
      cases hk : shift k s.frame.head <;> simp
      rename_i k'
      funext z
      cases z <;> simp [stepUpdate,bitAt,Update.eval]
      rename_i c sym
      by_cases he : c=s.frame.head <;> simp [he]

def slotFormula {q B : Nat} (g : List Literal) (old next : Nat)
    (f : Slot q B → Update) (z : Slot q B) : Formula :=
  match f z with
  | .copy => Clauses.copy g (RowCNF.id old z) (RowCNF.id next z)
  | .value b => Clauses.implies g ⟨RowCNF.id next z,b⟩

def caseFormula (m : Machine) {B : Nat} (old next xb wb : Nat) (c : Case m.q B) : Formula :=
  let g := guard old xb wb c
  match specification m c with
  | none => Clauses.forbid g
  | some f => (slots m.q B).flatMap (slotFormula g old next f)

theorem slotFormula_correct {q B : Nat} (a : Assignment) (g : List Literal) (old next : Nat)
    (f : Slot q B → Update) (z : Slot q B) :
    Model a (slotFormula g old next f z) ↔
      (All a g → a (RowCNF.id next z) = (f z).eval (a (RowCNF.id old z))) := by
  unfold slotFormula
  cases h : f z with
  | copy => simp [Clauses.copy_correct,Update.eval,eq_comm]
  | value b => simp [Clauses.implies_correct,Holds,Update.eval]

theorem caseFormula_correct (m : Machine) {B : Nat} (a : Assignment)
    (old next xb wb : Nat) (c : Case m.q B) :
    Model a (caseFormula m old next xb wb c) ↔
      (All a (guard old xb wb c) →
        match specification m c with
        | none => False
        | some f => ∀ z, a (RowCNF.id next z) = (f z).eval (a (RowCNF.id old z))) := by
  unfold caseFormula
  cases h : specification m c with
  | none => exact Clauses.forbid_correct _ _
  | some f =>
    rw [model_flatMap]
    constructor
    · intro h hg z
      exact (slotFormula_correct _ _ _ _ _ _).mp (h z (mem_slots z)) hg
    · intro h z _
      exact (slotFormula_correct _ _ _ _ _ _).mpr (fun hg => h hg z)

def stepFormula (m : Machine) (B old next xb wb : Nat) : Formula :=
  (choices m.q B).flatMap (caseFormula m old next xb wb)

theorem bitAt_inj {q B : Nat} {s t : Snapshot q B} (h : bitAt s = bitAt t) : s=t := by
  have hs := RowCNF.encode_matches 0 s
  have ht : Matches (RowCNF.encodeRow 0 s) 0 t := by
    intro z
    rw [hs z,h]
  exact RowCNF.matches_unique hs ht

/-- Soundness and completeness of the actual executable transition CNF,
    conditional only on valid representations of its two rows and tapes. -/
theorem step_correct (m : Machine) {B old next xb wb : Nat} {a : Assignment}
    {x w : Row B} {s t : Snapshot m.q B}
    (hs : Matches a old s) (ht : Matches a next t)
    (hx : TapeMatches a xb x) (hw : TapeMatches a wb w) :
    Model a (stepFormula m B old next xb wb) ↔ tick m x w s = some t := by
  have spec := tick_specification m x w s
  rw [stepFormula,model_flatMap]
  constructor
  · intro h
    have hc := (caseFormula_correct m a old next xb wb (actual x w s)).mp
      (h _ (mem_choices _)) ((guard_correct hs hx hw _).mpr rfl)
    cases he : specification m (actual x w s) with
    | none => simp [he] at hc
    | some f =>
      rw [he] at hc spec
      cases hstep : tick m x w s with
      | none => simp [hstep] at spec
      | some u =>
        have bits : bitAt u = bitAt t := by
          have eq : bitAt u = fun z => (f z).eval (bitAt s z) := by
            rw [hstep] at spec
            exact Option.some.inj spec
          funext z
          rw [congrFun eq,← hs z,← ht z,hc z]
        exact congrArg some (bitAt_inj bits)
  · intro h c _
    apply (caseFormula_correct m a old next xb wb c).mpr
    intro hg
    have eq := (guard_correct hs hx hw c).mp hg
    subst c
    rw [h] at spec
    cases he : specification m (actual x w s) with
    | none => simp [he] at spec
    | some f =>
      rw [he] at spec
      have bits : bitAt t = fun z => (f z).eval (bitAt s z) := Option.some.inj spec
      intro z
      rw [ht z,hs z,congrFun bits]

theorem sum_constant {α : Type} (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum = xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

/-- There are two halted cases and 27 q W³ running cases. -/
def caseCount (q B : Nat) : Nat := 2+q*(W B*(W B*(W B*27)))

theorem choices_length (q B : Nat) : (choices q B).length = caseCount q B := by
  simp [choices,List.length_flatMap,sum_constant,caseCount,Nat.add_comm]
  omega

theorem guard_length {q B : Nat} (old xb wb : Nat) (c : Case q B) :
    (guard old xb wb c).length ≤ 8 := by cases c <;> simp [guard]

theorem slotFormula_length {q B : Nat} (g : List Literal) (old next : Nat)
    (f : Slot q B → Update) (z : Slot q B) :
    (slotFormula g old next f z).length ≤ 2 := by
  unfold slotFormula
  cases f z <;> simp [Clauses.copy,Clauses.implies]

theorem caseFormula_length (m : Machine) {B : Nat} (old next xb wb : Nat) (c : Case m.q B) :
    (caseFormula m old next xb wb c).length ≤ 2*width m.q B := by
  unfold caseFormula
  cases h : specification m c with
  | none => simp [Clauses.forbid,width]; omega
  | some f =>
    have bound := flatMap_length_le (slots m.q B) (slotFormula (guard old xb wb c) old next f) 2
      (fun z _ => slotFormula_length _ _ _ _ z)
    rw [slots_length] at bound
    change ((slots m.q B).flatMap (slotFormula (guard old xb wb c) old next f)).length ≤ 2*width m.q B
    simpa [Nat.mul_comm] using bound

theorem step_clause_bound (m : Machine) (B old next xb wb : Nat) :
    (stepFormula m B old next xb wb).length ≤ caseCount m.q B*(2*width m.q B) := by
  have bound := flatMap_length_le (choices m.q B) (caseFormula m old next xb wb)
    (2*width m.q B) (fun c _ => caseFormula_length m old next xb wb c)
  rwa [choices_length] at bound

theorem slotFormula_width {q B : Nat} {g : List Literal} (old next : Nat)
    (f : Slot q B → Update) (z : Slot q B) (c : Clause)
    (h : c ∈ slotFormula g old next f z) :
    c.length ≤ g.length+2 := by
  unfold slotFormula at h
  cases hf : f z with
  | copy =>
    simp [Clauses.copy,Clauses.implies,hf] at h
    rcases h with rfl | rfl <;> simp
  | value b =>
    simp [Clauses.implies,hf] at h
    subst c
    simp

theorem caseFormula_width (m : Machine) {B : Nat} (old next xb wb : Nat)
    (choice : Case m.q B) (c : Clause)
    (h : c ∈ caseFormula m old next xb wb choice) : c.length ≤ 10 := by
  have len := guard_length old xb wb choice
  unfold caseFormula at h
  cases hs : specification m choice with
  | none =>
    simp [Clauses.forbid,hs] at h
    subst c
    simpa using Nat.le_trans len (by decide : 8 ≤ 10)
  | some f =>
    rw [hs] at h
    obtain ⟨z,_,mem⟩ := List.mem_flatMap.mp h
    have bound := slotFormula_width old next f z c mem
    omega

theorem step_width (m : Machine) (B old next xb wb : Nat) (c : Clause)
    (h : c ∈ stepFormula m B old next xb wb) : c.length ≤ 10 := by
  obtain ⟨choice,_,hc⟩ := List.mem_flatMap.mp h
  exact caseFormula_width m old next xb wb choice c hc

theorem literalCount_bound (f : Formula) (n : Nat) (h : ∀ c ∈ f, c.length ≤ n) :
    literalCount f ≤ n*f.length := by
  induction f with
  | nil => simp [literalCount]
  | cons c f ih =>
    have hc := h c (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    simp only [literalCount,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ] at *
    omega

theorem step_literal_bound (m : Machine) (B old next xb wb : Nat) :
    literalCount (stepFormula m B old next xb wb) ≤
      10*(caseCount m.q B*(2*width m.q B)) := by
  exact Nat.le_trans (literalCount_bound _ _ (step_width m B old next xb wb))
    (Nat.mul_le_mul_left 10 (step_clause_bound m B old next xb wb))

private def haltTrue : Machine where
  q := 1
  start := 0
  transition := fun _ _ _ _ => .halt true

private def leaveWindow : Machine where
  q := 1
  start := 0
  transition := fun s _ _ _ => .step s none .right .stay .stay

private def testBits (accept : Bool) : Assignment :=
  fun i => [2,3,6,7,8,9,10,13,16,17,18,19,20,if accept then 25 else 24].contains i

private def testModel (a : Assignment) (f : Formula) : Bool :=
  f.all (fun c => c.any (fun l => a l.index == l.positive))

#guard (choices 1 0).length == 29
#guard (slots 1 0).length == 10
#guard testModel (testBits true) (stepFormula haltTrue 0 6 16 0 3)
#guard !testModel (testBits false) (stepFormula haltTrue 0 6 16 0 3)
#guard !testModel (testBits true) (stepFormula leaveWindow 0 6 16 0 3)

end PvsNP.StepCNF
