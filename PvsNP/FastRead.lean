import PvsNP.SymbolicStep

/-!
Factor the unknown transition lookup into three finite-domain values:
the two symbols read by the machine and its selected action. No product
of input and work head positions is enumerated.
-/
set_option autoImplicit false
namespace PvsNP.FastRead
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (All Holds Selected oneHot oneHot_correct model_flatMap)
open RowCNF (Slot Matches symbolIndex bitAt W)
open Window (Row Coord Snapshot)
open SynthesisTable (Table Index tableId)
open StepCNF (positive positive_correct)

def inputId (base : Nat) (i : Fin 3) := base+i.val
def workId (base : Nat) (i : Fin 3) := base+3+i.val
def actionId {q : Nat} (base : Nat) (i : Index q) := base+6+i.val
def width (q : Nat) := 6+SynthesisTable.actionCount q

def readInputFormula (q B aux old xb : Nat) : Formula :=
  (List.finRange (W B)).flatMap fun i =>
    (List.finRange 3).flatMap fun j =>
      Clauses.implies [positive old (.input i : Slot q B),⟨TapeCNF.tapeId xb i j,true⟩]
        ⟨inputId aux j,true⟩

def readWorkFormula (q B aux old : Nat) : Formula :=
  (List.finRange (W B)).flatMap fun i =>
    (List.finRange 3).flatMap fun j =>
      Clauses.implies [positive old (.head i : Slot q B),positive old (.work i j : Slot q B)]
        ⟨workId aux j,true⟩

theorem input_correct {q B aux old xb : Nat} {a : Assignment} {s : Snapshot q B} {x : Row B}
    (hs : Matches a old s) (hx : TapeCNF.TapeMatches a xb x) {j : Fin 3}
    (hj : Selected a (inputId aux) j) :
    Model a (readInputFormula q B aux old xb) ↔ j=symbolIndex (x s.frame.input) := by
  simp only [readInputFormula,model_flatMap,List.mem_finRange,Clauses.implies_correct]
  constructor
  · intro h
    have yes := h s.frame.input True.intro (symbolIndex (x s.frame.input)) True.intro
      (by simp [Clauses.All,positive_correct hs,StepCNF.tape_positive hx,bitAt])
    exact ((Clauses.selected_true hj).mp yes).symm
  · intro eq i _ k _ hg
    have h : i=s.frame.input ∧ k=symbolIndex (x i) := by
      simpa [Clauses.All,positive_correct hs,StepCNF.tape_positive hx,bitAt] using hg
    obtain ⟨rfl,rfl⟩ := h
    exact (Clauses.selected_true hj).mpr eq.symm

theorem work_correct {q B aux old : Nat} {a : Assignment} {s : Snapshot q B}
    (hs : Matches a old s) {j : Fin 3} (hj : Selected a (workId aux) j) :
    Model a (readWorkFormula q B aux old) ↔ j=symbolIndex (s.frame.work s.frame.head) := by
  simp only [readWorkFormula,model_flatMap,List.mem_finRange,Clauses.implies_correct]
  constructor
  · intro h
    have yes := h s.frame.head True.intro (symbolIndex (s.frame.work s.frame.head)) True.intro
      (by simp [Clauses.All,positive_correct hs,bitAt])
    exact ((Clauses.selected_true hj).mp yes).symm
  · intro eq i _ k _ hg
    have h : i=s.frame.head ∧ k=symbolIndex (s.frame.work i) := by
      simpa [Clauses.All,positive_correct hs,bitAt] using hg
    obtain ⟨rfl,rfl⟩ := h
    exact (Clauses.selected_true hj).mpr eq.symm

def lookupFormula (q B aux old base : Nat) : Formula :=
  (List.finRange q).flatMap fun st =>
    (List.finRange 3).flatMap fun x =>
      (List.finRange 3).flatMap fun d =>
        (List.finRange (SynthesisTable.actionCount q)).flatMap fun i =>
          Clauses.implies [positive old (.state st : Slot q B),⟨inputId aux x,true⟩,
            ⟨workId aux d,true⟩,⟨tableId base st x d i,true⟩] ⟨actionId aux i,true⟩

theorem lookup_correct {q B aux old base : Nat} {a : Assignment} {s : Snapshot q B}
    {t : Table q} (hs : Matches a old s) (ht : SynthesisTable.Matches a base t)
    {x d : Fin 3} {i : Index q}
    (hx : Selected a (inputId aux) x) (hd : Selected a (workId aux) d)
    (hi : Selected a (actionId aux) i) :
    Model a (lookupFormula q B aux old base) ↔ i=t s.frame.state x d := by
  simp only [lookupFormula,model_flatMap,List.mem_finRange,Clauses.implies_correct]
  constructor
  · intro h
    have yes := h s.frame.state True.intro x True.intro d True.intro (t s.frame.state x d) True.intro
      (by simp [Clauses.All,positive_correct hs,bitAt]
          simp [Clauses.Holds,Clauses.selected_true hx,Clauses.selected_true hd,SynthesisTable.selected_action ht])
    exact ((Clauses.selected_true hi).mp yes).symm
  · intro eq st _ x' _ d' _ j _ hg
    have h : st=s.frame.state ∧ x'=x ∧ d'=d ∧ j=t st x' d' := by
      simp [Clauses.All,positive_correct hs,bitAt] at hg
      simpa [Clauses.Holds,Clauses.selected_true hx,Clauses.selected_true hd,SynthesisTable.selected_action ht] using hg
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (Clauses.selected_true hi).mpr eq.symm

def formula (q B aux old xb base : Nat) : Formula :=
  oneHot (inputId aux) ++ oneHot (workId aux) ++ oneHot (actionId (q:=q) aux) ++
  readInputFormula q B aux old xb ++ readWorkFormula q B aux old ++ lookupFormula q B aux old base

def selected {q B : Nat} (t : Table q) (x : Row B) (s : Snapshot q B) : Index q :=
  t s.frame.state (symbolIndex (x s.frame.input)) (symbolIndex (s.frame.work s.frame.head))

/-- Exact correspondence between auxiliary records and the actual lookup,
    even for halted rows (where the lookup is harmless and unused). -/
theorem formula_correct {q B aux old xb base : Nat} {a : Assignment} {s : Snapshot q B}
    {t : Table q} {x : Row B}
    (hs : Matches a old s) (hx : TapeCNF.TapeMatches a xb x) (ht : SynthesisTable.Matches a base t) :
    Model a (formula q B aux old xb base) ↔
      Selected a (inputId aux) (symbolIndex (x s.frame.input)) ∧
      Selected a (workId aux) (symbolIndex (s.frame.work s.frame.head)) ∧
      Selected a (actionId aux) (selected t x s) := by
  simp only [formula,model_append,oneHot_correct]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨j,hj⟩,⟨k,hk⟩⟩,⟨i,hi⟩⟩,hrx⟩,hrw⟩,hl⟩
    have ej := (input_correct hs hx hj).mp hrx
    have ek := (work_correct hs hk).mp hrw
    have ei := (lookup_correct hs ht hj hk hi).mp hl
    subst j; subst k; subst i
    exact ⟨hj,hk,hi⟩
  · rintro ⟨hj,hk,hi⟩
    exact ⟨⟨⟨⟨⟨⟨_,hj⟩,⟨_,hk⟩⟩,⟨_,hi⟩⟩,
      (input_correct hs hx hj).mpr rfl⟩,(work_correct hs hk).mpr rfl⟩,
      (lookup_correct hs ht hj hk hi).mpr rfl⟩

def encode {q B : Nat} (aux : Nat) (t : Table q) (x : Row B) (s : Snapshot q B)
    (fallback : Assignment) : Assignment :=
  fun v => if aux≤v ∧ v<aux+3 then decide (v=inputId aux (symbolIndex (x s.frame.input)))
    else if aux+3≤v ∧ v<aux+6 then decide (v=workId aux (symbolIndex (s.frame.work s.frame.head)))
    else if aux+6≤v ∧ v<aux+width q then decide (v=actionId aux (selected t x s))
    else fallback v

theorem encode_input {q B : Nat} (aux : Nat) (t : Table q) (x : Row B) (s : Snapshot q B) (f : Assignment) :
    Selected (encode aux t x s f) (inputId aux) (symbolIndex (x s.frame.input)) := by
  intro i
  have h : aux≤inputId aux i ∧ inputId aux i<aux+3 := by unfold inputId; omega
  unfold encode
  rw [ite_eq_left h]
  simp [inputId,Fin.ext_iff]

theorem encode_work {q B : Nat} (aux : Nat) (t : Table q) (x : Row B) (s : Snapshot q B) (f : Assignment) :
    Selected (encode aux t x s f) (workId aux) (symbolIndex (s.frame.work s.frame.head)) := by
  intro i
  have h : ¬ (aux≤workId aux i ∧ workId aux i<aux+3) := by unfold workId; omega
  have h' : aux+3≤workId aux i ∧ workId aux i<aux+6 := by unfold workId; omega
  unfold encode
  rw [ite_eq_right h,ite_eq_left h']
  simp [workId,Fin.ext_iff]

theorem encode_action {q B : Nat} (aux : Nat) (t : Table q) (x : Row B) (s : Snapshot q B) (f : Assignment) :
    Selected (encode aux t x s f) (actionId aux) (selected t x s) := by
  intro i
  have h : ¬ (aux≤actionId aux i ∧ actionId aux i<aux+3) := by unfold actionId; omega
  have h' : ¬ (aux+3≤actionId aux i ∧ actionId aux i<aux+6) := by unfold actionId; omega
  have h'' : aux+6≤actionId aux i ∧ actionId aux i<aux+width q := by unfold actionId width; omega
  unfold encode
  rw [ite_eq_right h,ite_eq_right h',ite_eq_left h'']
  simp [actionId,Fin.ext_iff]

theorem encode_outside {q B : Nat} (aux : Nat) (t : Table q) (x : Row B) (s : Snapshot q B)
    (f : Assignment) (v : Nat) (h : v<aux ∨ aux+width q≤v) : encode aux t x s f v=f v := by
  have w : 6≤width q := by unfold width; omega
  simp only [encode]
  split <;> rename_i g
  · omega
  split <;> rename_i g'
  · omega
  split <;> rename_i g''
  · omega
  · rfl

theorem input_count (q B aux old xb : Nat) : (readInputFormula q B aux old xb).length=3*W B := by
  simp [readInputFormula,Clauses.implies,List.length_flatMap,StepCNF.sum_constant,Nat.mul_comm]

theorem work_count (q B aux old : Nat) : (readWorkFormula q B aux old).length=3*W B := by
  simp [readWorkFormula,Clauses.implies,List.length_flatMap,StepCNF.sum_constant,Nat.mul_comm]

theorem lookup_count (q B aux old base : Nat) :
    (lookupFormula q B aux old base).length=9*q*SynthesisTable.actionCount q := by
  simp [lookupFormula,Clauses.implies,List.length_flatMap,StepCNF.sum_constant]
  rw [←Nat.mul_assoc 3 3,show 3*3=9 by decide]
  ac_rfl

end PvsNP.FastRead
