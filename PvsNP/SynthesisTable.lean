import PvsNP.TrialNormal
import PvsNP.RowCNF
import PvsNP.StepCNF

/-!
A shared unknown deterministic transition table encoded by Boolean
variables. This is the finite synthesis object, not a list of all machines.
Every sample computation will use the same chosen table.
-/
set_option autoImplicit false
namespace PvsNP.SynthesisTable
open CNF
open CircuitCNF (Assignment Model)
open Clauses (Selected oneHot oneHot_correct)
open TrialNormal (Instruction Program instructions instructions_length mem_instructions)
open RowCNF (symbolIndex symbolOf symbolOf_index symbolIndex_of)

def actionCount (q : Nat) : Nat := 2+27*q
abbrev Index (q : Nat) := Fin (actionCount q)

def decode {q : Nat} (i : Index q) : Instruction q :=
  (instructions q)[i.val]'(by rw [instructions_length]; exact i.isLt)

theorem decode_surjective {q : Nat} (a : Instruction q) : ∃ i : Index q, decode i=a := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (mem_instructions a)
  exact ⟨⟨i,by rwa [instructions_length] at hi⟩,eq⟩

abbrev Table (q : Nat) := Fin q → Fin 3 → Fin 3 → Index q

def program {q : Nat} (t : Table q) : Program q :=
  fun s a d => decode (t s (symbolIndex a) (symbolIndex d))

theorem program_surjective {q : Nat} (p : Program q) : ∃ t : Table q, program t=p := by
  classical
  let t : Table q := fun s a d => Classical.choose (decode_surjective (p s (symbolOf a) (symbolOf d)))
  refine ⟨t,?_⟩
  funext s a d
  change decode (t s (symbolIndex a) (symbolIndex d)) = p s a d
  have h := Classical.choose_spec (decode_surjective (p s (symbolOf (symbolIndex a)) (symbolOf (symbolIndex d))))
  simpa [t] using h

def entry {q : Nat} (s : Fin q) (a d : Fin 3) : Nat :=
  9*s.val+3*a.val+d.val

theorem entry_lt {q : Nat} (s : Fin q) (a d : Fin 3) : entry s a d < 9*q := by
  unfold entry
  omega

theorem entry_inj {q : Nat} {s t : Fin q} {a b d e : Fin 3}
    (h : entry s a d=entry t b e) : s=t ∧ a=b ∧ d=e := by
  unfold entry at h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩

def width (q : Nat) : Nat := 9*q*actionCount q

def tableId {q : Nat} (base : Nat) (s : Fin q) (a d : Fin 3) (j : Index q) : Nat :=
  base+entry s a d*actionCount q+j.val

theorem id_bounds {q : Nat} (base : Nat) (s : Fin q) (a d : Fin 3) (j : Index q) :
    base≤tableId base s a d j ∧ tableId base s a d j<base+width q := by
  have h := Nat.mul_le_mul_right (actionCount q) (show entry s a d+1 ≤ 9*q by
    have := entry_lt s a d; omega)
  rw [Nat.succ_mul] at h
  have hj := j.isLt
  unfold width tableId
  omega

theorem id_inj {q base : Nat} {s t : Fin q} {a b d e : Fin 3} {i j : Index q}
    (h : tableId base s a d i=tableId base t b e j) : s=t ∧ a=b ∧ d=e ∧ i=j := by
  have hi := i.isLt
  have hj := j.isLt
  have eq : entry s a d = entry t b e := by
    rcases Nat.lt_trichotomy (entry s a d) (entry t b e) with lt | eq | gt
    · have he := Nat.mul_le_mul_right (actionCount q) (show entry s a d+1≤entry t b e by omega)
      rw [Nat.succ_mul] at he
      unfold tableId at h
      omega
    · exact eq
    · have he := Nat.mul_le_mul_right (actionCount q) (show entry t b e+1≤entry s a d by omega)
      rw [Nat.succ_mul] at he
      unfold tableId at h
      omega
  obtain ⟨rfl,rfl,rfl⟩ := entry_inj eq
  exact ⟨rfl,rfl,rfl,Fin.ext (by unfold tableId at h; omega)⟩

def tableFormula (q base : Nat) : Formula :=
  (List.finRange q).flatMap (fun s =>
    (List.finRange 3).flatMap (fun a =>
      (List.finRange 3).flatMap (fun d => oneHot (tableId base s a d))))

def Matches {q : Nat} (a : Assignment) (base : Nat) (t : Table q) : Prop :=
  ∀ s x d, Selected a (tableId base s x d) (t s x d)

theorem table_correct (q base : Nat) (a : Assignment) :
    Model a (tableFormula q base) ↔ ∃ t : Table q, Matches a base t := by
  simp only [tableFormula,Clauses.model_flatMap]
  constructor
  · intro h
    classical
    have selected (s : Fin q) (x d : Fin 3) :=
      (oneHot_correct _ _).mp (h s (by simp) x (by simp) d (by simp))
    exact ⟨fun s x d => Classical.choose (selected s x d),
      fun s x d => Classical.choose_spec (selected s x d)⟩
  · rintro ⟨t,h⟩ s _ x _ d _
    exact (oneHot_correct _ _).mpr ⟨t s x d,h s x d⟩

theorem matches_unique {q base : Nat} {a : Assignment} {s t : Table q}
    (hs : Matches a base s) (ht : Matches a base t) : s=t := by
  funext st x d
  exact Clauses.selected_unique (hs st x d) (ht st x d)

theorem selected_action {q base : Nat} {a : Assignment} {t : Table q}
    (h : Matches a base t) (s : Fin q) (x d : Fin 3) (i : Index q) :
    a (tableId base s x d i)=true ↔ i=t s x d :=
  Clauses.selected_true (h s x d)

abbrev TableSlot (q : Nat) := Fin q × Fin 3 × Fin 3 × Index q

def slotId {q : Nat} (base : Nat) (z : TableSlot q) : Nat :=
  tableId base z.1 z.2.1 z.2.2.1 z.2.2.2

noncomputable def encode {q : Nat} (base : Nat) (t : Table q) (fallback : Assignment) : Assignment := by
  classical
  exact fun v =>
    if h : ∃ z : TableSlot q, slotId base z=v then
      let z := Classical.choose h
      decide (z.2.2.2=t z.1 z.2.1 z.2.2.1)
    else fallback v

theorem encode_matches {q : Nat} (base : Nat) (t : Table q) (fallback : Assignment) :
    Matches (encode base t fallback) base t := by
  intro s x d i
  have h : ∃ z : TableSlot q, slotId base z=tableId base s x d i := ⟨(s,x,d,i),rfl⟩
  unfold encode
  rw [dite_eq_left h]
  obtain ⟨hs,hx,hd,hi⟩ := id_inj (Classical.choose_spec h)
  simp [hs,hx,hd,hi]

theorem encode_outside {q : Nat} (base : Nat) (t : Table q) (fallback : Assignment)
    (i : Nat) (h : i<base ∨ base+width q≤i) :
    encode base t fallback i=fallback i := by
  have nh : ¬ ∃ z : TableSlot q, slotId base z=i := by
    rintro ⟨z,hz⟩
    have b := id_bounds base z.1 z.2.1 z.2.2.1 z.2.2.2
    change tableId base z.1 z.2.1 z.2.2.1 z.2.2.2=i at hz
    rw [hz] at b
    omega
  unfold encode
  rw [dite_eq_right nh]

theorem clauses_count (q base : Nat) :
    (tableFormula q base).length=9*q*(actionCount q*actionCount q+1) := by
  simp [tableFormula,List.length_flatMap,Clauses.oneHot_clauses,StepCNF.sum_constant]
  rw [←Nat.mul_assoc 3 3,show 3*3=9 by decide]
  ac_rfl

#guard actionCount 2 == 56
#guard width 2 == 1008
#guard (tableFormula 2 0).length == 56466

end PvsNP.SynthesisTable
