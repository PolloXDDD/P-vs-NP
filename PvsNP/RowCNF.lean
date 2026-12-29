import PvsNP.Clauses
import PvsNP.Window

/-!
One-hot encoding of a finite snapshot. Every field has a disjoint block
of Boolean variables, and every satisfying row decodes to one real frame.
-/
set_option autoImplicit false
namespace PvsNP.RowCNF
open CNF
open Window (Coord Snapshot Frame)
open Clauses (Selected oneHot oneHot_correct selected_unique selected_true)
open CircuitCNF (Assignment Model model_append)

abbrev W (B : Nat) := 2*B+1

def width (q B : Nat) : Nat := q+6*W B+3

def symbolIndex : Symbol → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def symbolOf : Fin 3 → Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

@[simp] theorem symbolOf_index (s : Symbol) : symbolOf (symbolIndex s) = s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

@[simp] theorem symbolIndex_of (i : Fin 3) : symbolIndex (symbolOf i) = i := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · have eq : i = 0 := Fin.ext h; subst i; rfl
  · have eq : i = 1 := Fin.ext h; subst i; rfl
  · have eq : i = 2 := Fin.ext h; subst i; rfl

inductive Slot (q B : Nat) where
  | state (i : Fin q)
  | input (i : Coord B)
  | cert (i : Coord B)
  | head (i : Coord B)
  | work (i : Coord B) (s : Fin 3)
  | result (s : Fin 3)
  deriving DecidableEq

def offset {q B : Nat} : Slot q B → Nat
  | .state i => i.val
  | .input i => q+i.val
  | .cert i => q+W B+i.val
  | .head i => q+2*W B+i.val
  | .work i s => q+3*W B+3*i.val+s.val
  | .result s => q+6*W B+s.val

theorem offset_lt {q B : Nat} (s : Slot q B) : offset s < width q B := by
  cases s <;> simp only [offset,width,W] <;> omega

theorem offset_inj {q B : Nat} {s t : Slot q B} (h : offset s = offset t) : s = t := by
  cases s <;> cases t <;> simp only [offset,W] at h <;>
    first | (congr 1 <;> apply Fin.ext <;> omega) | omega

def id {q B : Nat} (base : Nat) (s : Slot q B) : Nat := base+offset s

theorem id_bounds {q B : Nat} (base : Nat) (s : Slot q B) :
    base ≤ id base s ∧ id base s < base+width q B := by
  have h := offset_lt s
  simp only [id]
  omega

theorem id_inj {q B : Nat} {base : Nat} {s t : Slot q B} (h : id base s = id base t) : s=t :=
  offset_inj (by unfold id at h; omega)

/-- Adjacent time blocks cannot share any variable. -/
theorem blocks_disjoint {q B : Nat} {base next : Nat} (sep : base+width q B ≤ next)
    (s t : Slot q B) : id base s ≠ id next t := by
  have a := id_bounds base s
  have b := id_bounds next t
  omega

def bitAt {q B : Nat} (s : Snapshot q B) : Slot q B → Bool
  | .state i => decide (i=s.frame.state)
  | .input i => decide (i=s.frame.input)
  | .cert i => decide (i=s.frame.cert)
  | .head i => decide (i=s.frame.head)
  | .work i sym => decide (sym=symbolIndex (s.frame.work i))
  | .result sym => decide (sym=symbolIndex s.result)

def Matches {q B : Nat} (a : Assignment) (base : Nat) (s : Snapshot q B) : Prop :=
  ∀ t : Slot q B, a (id base t) = bitAt s t

def rowFormula (q B base : Nat) : Formula :=
  oneHot (fun i : Fin q => id base (.state i : Slot q B)) ++
  oneHot (fun i : Coord B => id base (.input i : Slot q B)) ++
  oneHot (fun i : Coord B => id base (.cert i : Slot q B)) ++
  oneHot (fun i : Coord B => id base (.head i : Slot q B)) ++
  oneHot (fun i : Fin 3 => id base (.result i : Slot q B)) ++
  (List.finRange (W B)).flatMap (fun i => oneHot (fun z : Fin 3 => id base (.work i z : Slot q B)))

/-- All and only genuinely encoded snapshots satisfy the row constraints.
    No injectivity hypothesis is silently assumed for the satisfying model. -/
theorem row_correct (q B base : Nat) (a : Assignment) :
    Model a (rowFormula q B base) ↔ ∃ s : Snapshot q B, Matches a base s := by
  simp only [rowFormula,model_append,oneHot_correct,Clauses.model_flatMap,List.mem_finRange]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨st,hs⟩,⟨ip,hi⟩⟩,⟨cp,hc⟩⟩,⟨hp,hh⟩⟩,⟨res,hr⟩⟩,work⟩
    classical
    let sym : Coord B → Fin 3 := fun i => Classical.choose (work i True.intro)
    have hw (i : Coord B) := Classical.choose_spec (work i True.intro)
    let s : Snapshot q B := ⟨⟨st,ip,cp,hp,fun i => symbolOf (sym i)⟩,symbolOf res⟩
    refine ⟨s,fun z => ?_⟩
    cases z with
    | state i => exact hs i
    | input i => exact hi i
    | cert i => exact hc i
    | head i => exact hh i
    | work i j => simpa [s,bitAt,sym] using hw i j
    | result j => simpa [s,bitAt] using hr j
  · rintro ⟨s,h⟩
    refine ⟨⟨⟨⟨⟨⟨s.frame.state,fun i => h (.state i)⟩,
      ⟨s.frame.input,fun i => h (.input i)⟩⟩,
      ⟨s.frame.cert,fun i => h (.cert i)⟩⟩,
      ⟨s.frame.head,fun i => h (.head i)⟩⟩,
      ⟨symbolIndex s.result,fun i => h (.result i)⟩⟩,
      fun i _ => ⟨symbolIndex (s.frame.work i),fun j => h (.work i j)⟩⟩

theorem matches_unique {q B base : Nat} {a : Assignment} {s t : Snapshot q B}
    (hs : Matches a base s) (ht : Matches a base t) : s=t := by
  have st : s.frame.state=t.frame.state := selected_unique
    (id:=fun i => id base (.state i : Slot q B)) (fun i => hs (.state i)) (fun i => ht (.state i))
  have ip : s.frame.input=t.frame.input := selected_unique
    (id:=fun i => id base (.input i : Slot q B)) (fun i => hs (.input i)) (fun i => ht (.input i))
  have cp : s.frame.cert=t.frame.cert := selected_unique
    (id:=fun i => id base (.cert i : Slot q B)) (fun i => hs (.cert i)) (fun i => ht (.cert i))
  have hp : s.frame.head=t.frame.head := selected_unique
    (id:=fun i => id base (.head i : Slot q B)) (fun i => hs (.head i)) (fun i => ht (.head i))
  have wp : s.frame.work=t.frame.work := by
    funext i
    have eq : symbolIndex (s.frame.work i) = symbolIndex (t.frame.work i) := selected_unique
      (id:=fun j => id base (.work i j : Slot q B)) (fun j => hs (.work i j)) (fun j => ht (.work i j))
    exact (symbolOf_index _).symm.trans ((congrArg symbolOf eq).trans (symbolOf_index _))
  have rp : s.result=t.result := by
    have eq : symbolIndex s.result = symbolIndex t.result := selected_unique
      (id:=fun i => id base (.result i : Slot q B)) (fun i => hs (.result i)) (fun i => ht (.result i))
    exact (symbolOf_index _).symm.trans ((congrArg symbolOf eq).trans (symbolOf_index _))
  cases s with
  | mk f r =>
    cases t with
    | mk g u =>
      cases f
      cases g
      simp_all

/-- This is a semantic assignment witness, not a SAT-search algorithm.
    The executable row formula itself never uses choice. -/
noncomputable def encodeRow {q B : Nat} (base : Nat) (s : Snapshot q B) : Assignment := by
  classical
  exact fun i => if h : ∃ t : Slot q B, id base t = i then bitAt s (Classical.choose h) else false

theorem encode_matches {q B : Nat} (base : Nat) (s : Snapshot q B) :
    Matches (encodeRow base s) base s := by
  intro t
  have h : ∃ u : Slot q B, id base u = id base t := ⟨t,rfl⟩
  unfold encodeRow
  rw [dite_eq_left h]
  have eq := id_inj (Classical.choose_spec h)
  rw [eq]

theorem row_satisfiable {q B : Nat} (base : Nat) (s : Snapshot q B) :
    Satisfiable (rowFormula q B base) :=
  ⟨encodeRow base s,(row_correct _ _ _ _).mpr ⟨s,encode_matches base s⟩⟩

theorem row_clause_count (q B base : Nat) :
    (rowFormula q B base).length = q*q+3*(W B)*(W B)+10*W B+14 := by
  have aux (ls : List (Coord B)) :
      (ls.flatMap (fun i => oneHot (fun z : Fin 3 => id base (.work i z : Slot q B)))).length =
        10*ls.length := by
    induction ls with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.flatMap_cons,List.length_append,Clauses.oneHot_clauses,ih,List.length_cons]
      omega
  simp only [rowFormula,List.length_append,Clauses.oneHot_clauses,aux,List.length_finRange,Nat.mul_assoc]
  simp only [W] at *
  omega

theorem row_literal_count (q B base : Nat) :
    literalCount (rowFormula q B base) = q+2*q*q+6*(W B)*(W B)+24*W B+21 := by
  have aux (ls : List (Coord B)) :
      (ls.flatMap (fun i => oneHot (fun z : Fin 3 => id base (.work i z : Slot q B)))).flatten.length =
        21*ls.length := by
    induction ls with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.flatMap_cons,List.flatten_append,List.length_append,ih,List.length_cons]
      have h := Clauses.oneHot_literals (fun z : Fin 3 => id base (.work i z : Slot q B))
      change (oneHot (fun z : Fin 3 => id base (.work i z : Slot q B))).flatten.length = 3+2*3*3 at h
      rw [h]
      omega
  have hstate := Clauses.oneHot_literals (fun i : Fin q => id base (.state i : Slot q B))
  have hi := Clauses.oneHot_literals (fun i : Coord B => id base (.input i : Slot q B))
  have hc := Clauses.oneHot_literals (fun i : Coord B => id base (.cert i : Slot q B))
  have hh := Clauses.oneHot_literals (fun i : Coord B => id base (.head i : Slot q B))
  have hr := Clauses.oneHot_literals (fun i : Fin 3 => id base (.result i : Slot q B))
  unfold literalCount at *
  simp only [rowFormula,List.flatten_append,List.length_append,aux,List.length_finRange]
  rw [hstate,hi,hc,hh,hr]
  simp only [W,Nat.mul_assoc] at *
  omega

/-- Entire time rows occupy disjoint intervals of fixed width. A prefix
    of variables before start remains available for the read-only tapes. -/
def rowBase (q B start t : Nat) : Nat := start+t*width q B

theorem rowBase_sep (q B start : Nat) {i j : Nat} (h : i < j) :
    rowBase q B start i + width q B ≤ rowBase q B start j := by
  have le := Nat.mul_le_mul_right (width q B) (show i+1 ≤ j by omega)
  rw [Nat.succ_mul] at le
  unfold rowBase
  omega

theorem table_id_inj {q B start : Nat} {i j : Nat} {s t : Slot q B}
    (h : id (rowBase q B start i) s = id (rowBase q B start j) t) : i=j ∧ s=t := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact (blocks_disjoint (rowBase_sep q B start lt) s t h).elim
  · subst j
    exact ⟨rfl,id_inj h⟩
  · exact (blocks_disjoint (rowBase_sep q B start gt) t s h.symm).elim

/-- Combine every prescribed finite snapshot into a single assignment.
    This semantic witness leaves the prefix below start unconstrained. -/
noncomputable def encodeTable {q B n : Nat} (start : Nat) (rows : Fin n → Snapshot q B)
    (prefixBits : Assignment) : Assignment := by
  classical
  exact fun i =>
    if h : ∃ p : Fin n × Slot q B, id (rowBase q B start p.1.val) p.2 = i then
      let p := Classical.choose h
      bitAt (rows p.1) p.2
    else prefixBits i

theorem table_matches {q B n : Nat} (start : Nat) (rows : Fin n → Snapshot q B)
    (prefixBits : Assignment) (i : Fin n) :
    Matches (encodeTable start rows prefixBits) (rowBase q B start i.val) (rows i) := by
  intro s
  have h : ∃ p : Fin n × Slot q B, id (rowBase q B start p.1.val) p.2 =
      id (rowBase q B start i.val) s := ⟨(i,s),rfl⟩
  unfold encodeTable
  rw [dite_eq_left h]
  obtain ⟨h1,h2⟩ := table_id_inj (Classical.choose_spec h)
  have he : (Classical.choose h).1 = i := Fin.ext h1
  simp [he,h2]

theorem table_prefix {q B n : Nat} (start : Nat) (rows : Fin n → Snapshot q B)
    (prefixBits : Assignment) (i : Nat) (hi : i < start) :
    encodeTable start rows prefixBits i = prefixBits i := by
  have h : ¬ ∃ p : Fin n × Slot q B, id (rowBase q B start p.1.val) p.2 = i := by
    rintro ⟨p,hp⟩
    have lb := (id_bounds (rowBase q B start p.1.val) p.2).1
    rw [hp] at lb
    unfold rowBase at lb
    omega
  unfold encodeTable
  rw [dite_eq_right h]

private def sampleRow : Snapshot 2 1 :=
  ⟨⟨1,1,0,2,fun i => if i=2 then some true else none⟩,some false⟩

#guard width 2 1 == 23
#guard (rowFormula 2 1 0).length == 75
#guard literalCount (rowFormula 2 1 0) == 157
#guard bitAt sampleRow (.work 2 2) == true
#guard bitAt sampleRow (.result 1) == true
#guard bitAt sampleRow (.result 0) == false

end PvsNP.RowCNF
