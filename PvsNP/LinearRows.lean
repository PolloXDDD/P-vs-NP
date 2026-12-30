import PvsNP.LinearOneHot
import PvsNP.RowCNF

/-!
Linear one-hot head constraints with three disjoint prefix banks per row.
The other fields have small domains and retain the existing constraints.
-/
set_option autoImplicit false
namespace PvsNP.LinearRows
open CNF
open CircuitCNF (Assignment Model model_append)
open RowCNF (Slot Matches W rowBase)
open Window (Coord Snapshot)
open Clauses (Selected model_flatMap)
open LinearOneHot (PrefixMatches prefixId)

def bankWidth (B : Nat) := 3*(W B+1)
def bankBase (B start i : Nat) := start+i*bankWidth B
def fieldBase (B base : Nat) (h : Fin 3) := base+h.val*(W B+1)

def headSlot {q B : Nat} (h : Fin 3) (j : Coord B) : Slot q B :=
  if h.val=0 then .input j else if h.val=1 then .cert j else .head j

def headPos {q B : Nat} (s : Snapshot q B) (h : Fin 3) : Coord B :=
  if h.val=0 then s.frame.input else if h.val=1 then s.frame.cert else s.frame.head

theorem head_selected {q B old : Nat} {a : Assignment} {s : Snapshot q B}
    (hs : Matches a old s) (h : Fin 3) :
    Selected a (fun j => RowCNF.id old (headSlot (q:=q) h j)) (headPos s h) := by
  intro j
  unfold headSlot headPos
  split <;> rename_i e
  · exact hs (.input j)
  · split <;> rename_i e'
    · exact hs (.cert j)
    · exact hs (.head j)

def Prefixes {q B : Nat} (a : Assignment) (base : Nat) (s : Snapshot q B) : Prop :=
  ∀ h : Fin 3, PrefixMatches a (prefixId (fieldBase B base h)) (headPos s h)

def rowFormula (q B old base : Nat) : Formula :=
  Clauses.oneHot (fun i : Fin q => RowCNF.id old (.state i : Slot q B)) ++
  (List.finRange 3).flatMap (fun h =>
    LinearOneHot.formula (fun j => RowCNF.id old (headSlot (q:=q) (B:=B) h j))
      (prefixId (fieldBase B base h))) ++
  Clauses.oneHot (fun i : Fin 3 => RowCNF.id old (.result i : Slot q B)) ++
  (List.finRange (W B)).flatMap (fun i => Clauses.oneHot
    (fun z : Fin 3 => RowCNF.id old (.work i z : Slot q B)))

theorem row_original {q B old base : Nat} {a : Assignment}
    (h : Model a (rowFormula q B old base)) : Model a (RowCNF.rowFormula q B old) := by
  simp only [rowFormula,model_append,model_flatMap,List.mem_finRange] at h
  obtain ⟨⟨⟨st,heads⟩,res⟩,work⟩ := h
  simp only [RowCNF.rowFormula,model_append,model_flatMap,List.mem_finRange]
  exact ⟨⟨⟨⟨⟨st,LinearOneHot.original_of_model (heads 0 True.intro)⟩,
    LinearOneHot.original_of_model (heads 1 True.intro)⟩,
    LinearOneHot.original_of_model (heads 2 True.intro)⟩,res⟩,work⟩

theorem row_correct (q B old base : Nat) (a : Assignment) :
    Model a (rowFormula q B old base) ↔
      ∃ s : Snapshot q B, Matches a old s ∧ Prefixes a base s := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (RowCNF.row_correct _ _ _ _).mp (row_original h)
    refine ⟨s,hs,?_⟩
    intro j
    simp only [rowFormula,model_append,model_flatMap,List.mem_finRange] at h
    exact LinearOneHot.prefix_forced (head_selected hs j) (h.1.1.2 j True.intro)
  · rintro ⟨s,hs,hp⟩
    simp only [rowFormula,model_append,model_flatMap,List.mem_finRange]
    have h := (RowCNF.row_correct _ _ _ _).mpr ⟨s,hs⟩
    simp only [RowCNF.rowFormula,model_append,model_flatMap,List.mem_finRange] at h
    exact ⟨⟨⟨h.1.1.1.1.1,fun j _ => LinearOneHot.formula_complete (head_selected hs j) (hp j)⟩,
      h.1.2⟩,h.2⟩

theorem row_count (q B old base : Nat) :
    (rowFormula q B old base).length=q*q+19*W B+14 := by
  have work := StepCNF.flatMap_length_const (List.finRange (W B))
    (fun i => Clauses.oneHot (fun z : Fin 3 => RowCNF.id old (.work i z : Slot q B))) 10
    (fun _ _ => Clauses.oneHot_clauses _)
  have heads := StepCNF.flatMap_length_const (List.finRange 3)
    (fun h => LinearOneHot.formula (fun j => RowCNF.id old (headSlot (q:=q) (B:=B) h j))
      (prefixId (fieldBase B base h))) (1+3*W B) (fun _ _ => LinearOneHot.clauses_count _ _)
  simp only [rowFormula,List.length_append,Clauses.oneHot_clauses,work,heads,List.length_finRange]
  omega

def RowsPrefixes {q B T : Nat} (a : Assignment) (base : Nat)
    (rows : Fin (T+1) → Snapshot q B) : Prop :=
  ∀ i, Prefixes a (bankBase B base i.val) (rows i)

def rowsFormula (q B T start base : Nat) : Formula :=
  (List.finRange (T+1)).flatMap fun i =>
    rowFormula q B (rowBase q B start i.val) (bankBase B base i.val)

theorem rows_correct {q B T start base : Nat} {a : Assignment} :
    Model a (rowsFormula q B T start base) ↔
      ∃ rows : Fin (T+1) → Snapshot q B,
        (∀ i, Matches a (rowBase q B start i.val) (rows i)) ∧ RowsPrefixes a base rows := by
  simp only [rowsFormula,model_flatMap,List.mem_finRange,row_correct]
  constructor
  · intro h
    classical
    let rows : Fin (T+1) → Snapshot q B := fun i => Classical.choose (h i True.intro)
    refine ⟨rows,fun i => (Classical.choose_spec (h i True.intro)).1,
      fun i => (Classical.choose_spec (h i True.intro)).2⟩
  · rintro ⟨rows,hm,hp⟩ i _
    exact ⟨rows i,hm i,hp i⟩

/-- Every prefix variable in a bank has a unique row, field and coordinate.
    Defining the extension by its inverse index keeps the witness executable. -/
def encode {q B T : Nat} (base : Nat) (rows : Fin (T+1) → Snapshot q B)
    (fallback : Assignment) : Assignment :=
  fun v =>
    let offset := v-base
    let i := offset / bankWidth B
    let h := (offset % bankWidth B)/(W B+1)
    let k := offset % (W B+1)
    if ok : base≤v ∧ i<T+1 ∧ h<3 then
      decide ((headPos (rows ⟨i,ok.2.1⟩) ⟨h,ok.2.2⟩).val<k)
    else fallback v

theorem bank_pos (B : Nat) : 0<bankWidth B := by unfold bankWidth; omega

theorem prefix_range {B : Nat} (base : Nat) (i : Nat) (h : Fin 3) (k : Fin (W B+1)) :
    bankBase B base i ≤ prefixId (fieldBase B (bankBase B base i) h) k ∧
    prefixId (fieldBase B (bankBase B base i) h) k < bankBase B base i+bankWidth B := by
  have le := Nat.mul_le_mul_right (W B+1) (show h.val+1≤3 by omega)
  rw [Nat.add_mul] at le
  unfold prefixId fieldBase bankWidth
  omega

theorem encode_outside {q B T : Nat} (base : Nat) (rows : Fin (T+1) → Snapshot q B)
    (fallback : Assignment) (v : Nat) (h : v<base ∨ base+(T+1)*bankWidth B≤v) :
    encode base rows fallback v=fallback v := by
  unfold encode
  apply dite_eq_right
  intro ok
  have lt := (Nat.div_lt_iff_lt_mul (bank_pos B)).mp ok.2.1
  omega

theorem encode_matches {q B T : Nat} (base : Nat) (rows : Fin (T+1) → Snapshot q B)
    (fallback : Assignment) : RowsPrefixes (encode base rows fallback) base rows := by
  intro i h k
  let v := prefixId (fieldBase B (bankBase B base i.val) h) k
  have eq : v-base=i.val*bankWidth B+(h.val*(W B+1)+k.val) := by
    unfold v prefixId fieldBase bankBase
    omega
  have vi : h.val*(W B+1)+k.val<bankWidth B := by
    have le := Nat.mul_le_mul_right (W B+1) (show h.val+1≤3 by omega)
    rw [Nat.add_mul] at le
    have klt : k.val < W B+1 := k.isLt
    unfold bankWidth
    omega
  have pos : 0<W B+1 := by omega
  have di : (v-base)/bankWidth B=i.val := by
    rw [eq,Nat.mul_comm i.val (bankWidth B),Nat.mul_add_div (bank_pos B),Nat.div_eq_of_lt vi,Nat.add_zero]
  have rm : (v-base)%bankWidth B=h.val*(W B+1)+k.val := by
    rw [eq,Nat.mul_comm i.val (bankWidth B),Nat.mul_add_mod,Nat.mod_eq_of_lt vi]
  have dh : (v-base)%bankWidth B/(W B+1)=h.val := by
    rw [rm,Nat.mul_comm h.val (W B+1),Nat.mul_add_div pos,Nat.div_eq_of_lt k.isLt,Nat.add_zero]
  have km : (v-base)%(W B+1)=k.val := by
    rw [eq]
    unfold bankWidth
    rw [←Nat.mul_assoc i.val 3 (W B+1),←Nat.add_assoc,←Nat.add_mul,
      Nat.mul_comm (i.val*3+h.val) (W B+1),Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt]
  have ok : base≤v ∧ (v-base)/bankWidth B<T+1 ∧ (v-base)%bankWidth B/(W B+1)<3 := by
    rw [di,dh]
    unfold v prefixId fieldBase bankBase
    omega
  change encode base rows fallback v=_
  unfold encode
  rw [dite_eq_left ok,km]
  have ei : (⟨(v-base)/bankWidth B,ok.2.1⟩ : Fin (T+1))=i := Fin.ext di
  have eh : (⟨(v-base)%bankWidth B/(W B+1),ok.2.2⟩ : Fin 3)=h := Fin.ext dh
  rw [ei,eh]

end PvsNP.LinearRows
