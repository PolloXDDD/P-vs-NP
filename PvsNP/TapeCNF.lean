import PvsNP.RowCNF

/-! One-hot rows for read-only tapes, with exact certificate length constraints. -/
set_option autoImplicit false
namespace PvsNP.TapeCNF
open CNF
open CircuitCNF (Assignment Model model_append)
open Clauses (oneHot oneHot_correct Selected selected_unique selected_true All Holds model_flatMap model_single)
open RowCNF (symbolIndex symbolOf symbolOf_index symbolIndex_of W)
open Window (Coord Row pos pos_inside cut)

def tapeWidth (B : Nat) : Nat := 3*W B

def tapeId {B : Nat} (base : Nat) (i : Coord B) (s : Fin 3) : Nat :=
  base+3*i.val+s.val

theorem tapeId_bounds {B : Nat} (base : Nat) (i : Coord B) (s : Fin 3) :
    base ≤ tapeId base i s ∧ tapeId base i s < base+tapeWidth B := by
  simp only [tapeId,tapeWidth,W]
  omega

theorem tapeId_inj {B base : Nat} {i j : Coord B} {s t : Fin 3}
    (h : tapeId base i s = tapeId base j t) : i=j ∧ s=t := by
  simp only [tapeId] at h
  constructor <;> apply Fin.ext <;> omega

def TapeMatches {B : Nat} (a : Assignment) (base : Nat) (t : Row B) : Prop :=
  ∀ i, Selected a (tapeId base i) (symbolIndex (t i))

def tapeFormula (B base : Nat) : Formula :=
  (List.finRange (W B)).flatMap (fun i => oneHot (tapeId base i))

theorem tape_correct (B base : Nat) (a : Assignment) :
    Model a (tapeFormula B base) ↔ ∃ t : Row B, TapeMatches a base t := by
  rw [tapeFormula,model_flatMap]
  constructor
  · intro h
    classical
    have chosen (i : Coord B) := (oneHot_correct _ _).mp (h i (by simp))
    let t : Row B := fun i => symbolOf (Classical.choose (chosen i))
    refine ⟨t,fun i => ?_⟩
    simpa [t] using Classical.choose_spec (chosen i)
  · rintro ⟨t,h⟩ i _
    exact (oneHot_correct _ _).mpr ⟨symbolIndex (t i),h i⟩

theorem tape_unique {B base : Nat} {a : Assignment} {t u : Row B}
    (ht : TapeMatches a base t) (hu : TapeMatches a base u) : t=u := by
  funext i
  have eq := selected_unique (ht i) (hu i)
  exact (symbolOf_index _).symm.trans ((congrArg symbolOf eq).trans (symbolOf_index _))

theorem tape_read {B base : Nat} {a : Assignment} {t : Row B}
    (h : TapeMatches a base t) (i : Coord B) (s : Symbol) :
    a (tapeId base i (symbolIndex s)) = true ↔ t i = s := by
  rw [selected_true (h i)]
  constructor
  · intro eq
    exact (symbolOf_index _).symm.trans ((congrArg symbolOf eq.symm).trans (symbolOf_index _))
  · intro eq; rw [eq]

/-- Fixed input cells are asserted by one positive unit each. -/
def fixed {B : Nat} (base : Nat) (t : Row B) : Formula :=
  (List.finRange (W B)).map (fun i => [⟨tapeId base i (symbolIndex (t i)),true⟩])

theorem fixed_correct {B base : Nat} {a : Assignment} {t u : Row B}
    (h : TapeMatches a base u) :
    Model a (fixed base t) ↔ u=t := by
  constructor
  · intro m
    funext i
    have hc : [⟨tapeId base i (symbolIndex (t i)),true⟩] ∈ fixed base t :=
      List.mem_map.mpr ⟨i,by simp,rfl⟩
    exact (tape_read h i (t i)).mp (by simpa using m _ hc)
  · intro eq c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    refine ⟨⟨tapeId base i (symbolIndex (t i)),true⟩,List.mem_cons_self,?_⟩
    exact (tape_read h i (t i)).mpr (congrFun eq i)

/-- Exactly ell certificate bits: cells with nonnegative coordinate
    smaller than ell are nonblank, all other cells are blank. One unit
    suffices per cell because one-hot validity is checked independently. -/
def lengthFormula (B base ell : Nat) : Formula :=
  (List.finRange (W B)).map (fun i =>
    [⟨tapeId base i (symbolIndex none),!(decide (0 ≤ pos i ∧ pos i < (ell : Int)))⟩])

def LengthShape {B : Nat} (t : Row B) (ell : Nat) : Prop :=
  ∀ i, t i = none ↔ ¬ (0 ≤ pos i ∧ pos i < (ell : Int))

theorem length_correct {B base ell : Nat} {a : Assignment} {t : Row B}
    (h : TapeMatches a base t) :
    Model a (lengthFormula B base ell) ↔ LengthShape t ell := by
  constructor
  · intro m i
    have hc : [⟨tapeId base i (symbolIndex none),!(decide (0 ≤ pos i ∧ pos i < (ell : Int)))⟩] ∈ lengthFormula B base ell :=
      List.mem_map.mpr ⟨i,by simp,rfl⟩
    have hu : a (tapeId base i (symbolIndex none)) = !(decide (0 ≤ pos i ∧ pos i < (ell : Int))) := by
      simpa using m _ hc
    rw [← tape_read h i none,hu]
    by_cases hi : 0 ≤ pos i ∧ pos i < (ell : Int) <;> simp [hi]
  · intro m c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    refine ⟨⟨tapeId base i (symbolIndex none),!(decide (0 ≤ pos i ∧ pos i < (ell : Int)))⟩,List.mem_cons_self,?_⟩
    have hs := (tape_read h i none).trans (m i)
    by_cases hi : 0 ≤ pos i ∧ pos i < (ell : Int)
    · have hb : a (tapeId base i (symbolIndex none)) = false := by
        cases hv : a (tapeId base i (symbolIndex none))
        · rfl
        · exact (hs.mp hv hi).elim
      simpa [hi] using hb
    · simpa [hi] using hs.mpr hi

theorem load_none (w : Bits) (z : Int) :
    load w z = none ↔ ¬ (0 ≤ z ∧ z < (w.length : Int)) := by
  unfold load
  by_cases h : z < 0
  · simp [h,show ¬ 0 ≤ z by omega]
  · have eq : z.toNat < w.length ↔ z < (w.length : Int) := by omega
    by_cases ht : z.toNat < w.length
    · simp [h,show 0 ≤ z by omega,eq.mp ht]
    · simp [h,List.getElem?_eq_none (by omega : w.length ≤ z.toNat),show ¬ z < (w.length : Int) from fun hz => ht (eq.mpr hz)]

theorem cut_shape {B : Nat} (w : Bits) : LengthShape (cut (B:=B) (load w)) w.length :=
  fun i => load_none w (pos i)

/-- A well-shaped finite tape of length at most B+1 is the cut of a
    genuine binary list, not a fictitious third-valued certificate. -/
theorem shape_exists {B ell : Nat} (t : Row B) (le : ell ≤ B+1)
    (shape : LengthShape t ell) :
    ∃ w : Bits, w.length=ell ∧ cut (load w)=t := by
  let w : Bits := List.ofFn (fun i : Fin ell =>
    (t (Window.coord B (i.val : Int) (by
      have h := i.isLt
      unfold Window.Inside
      omega))).getD false)
  have len : w.length=ell := by simp [w]
  refine ⟨w,len,?_⟩
  funext i
  by_cases h : 0 ≤ pos i ∧ pos i < (ell : Int)
  · have lt : (pos i).toNat < ell := by omega
    have lt' : (pos i).toNat < w.length := by omega
    have hn : ¬ t i = none := fun he => (shape i).mp he h
    have coordEq : Window.coord B ((pos i).toNat : Int) (by
          have hp := pos_inside i
          unfold Window.Inside at *
          omega) = i := by
      apply Window.pos_inj
      rw [Window.pos_coord]
      omega
    change load w (pos i) = t i
    unfold load
    rw [ite_eq_right (by omega : ¬ pos i < 0),List.getElem?_eq_getElem lt']
    simp only [w,List.getElem_ofFn,coordEq]
    cases ht : t i with
    | none => exact (hn ht).elim
    | some b => rfl
  · change load w (pos i) = t i
    have hb := (shape i).mpr h
    rw [hb,load_none,len]
    exact h

theorem exact_length_iff {B ell : Nat} (t : Row B) (le : ell ≤ B+1) :
    LengthShape t ell ↔ ∃ w : Bits, w.length=ell ∧ cut (load w)=t := by
  constructor
  · exact shape_exists t le
  · rintro ⟨w,len,rfl⟩
    rw [←len]
    exact cut_shape w

/-- A one-hot selector chooses the certificate length in 0..cap.
    Guarded length formulas are concrete clauses, not a disjunction
    over the exponentially many possible certificates. -/
def lengthId {cap : Nat} (base : Nat) (i : Fin (cap+1)) : Nat := base+i.val

def boundedLength (B tapeBase lenBase cap : Nat) : Formula :=
  oneHot (lengthId (cap:=cap) lenBase) ++
    (List.finRange (cap+1)).flatMap (fun l =>
      Clauses.guardFormula [⟨lengthId lenBase l,true⟩] (lengthFormula B tapeBase l.val))

theorem boundedLength_correct {B tapeBase lenBase cap : Nat} {a : Assignment} {t : Row B}
    (h : TapeMatches a tapeBase t) :
    Model a (boundedLength B tapeBase lenBase cap) ↔
      ∃ l : Fin (cap+1), Selected a (lengthId lenBase) l ∧ LengthShape t l.val := by
  rw [boundedLength,model_append,oneHot_correct,model_flatMap]
  constructor
  · rintro ⟨⟨l,sel⟩,guard⟩
    refine ⟨l,sel,(length_correct h).mp ?_⟩
    apply (Clauses.guardFormula_correct _ _ _).mp (guard l (by simp))
    exact (Clauses.all_single _ _).mpr (by exact (selected_true sel).mpr rfl)
  · rintro ⟨l,sel,shape⟩
    refine ⟨⟨l,sel⟩,fun k _ => ?_⟩
    apply (Clauses.guardFormula_correct _ _ _).mpr
    intro hg
    have eq : k=l := (selected_true sel).mp ((Clauses.all_single _ _).mp hg)
    subst k
    exact (length_correct h).mpr shape

theorem boundedLength_exists {B tapeBase lenBase cap : Nat} {a : Assignment} {t : Row B}
    (h : TapeMatches a tapeBase t) (caple : cap ≤ B+1)
    (ok : Model a (boundedLength B tapeBase lenBase cap)) :
    ∃ w : Bits, w.length ≤ cap ∧ cut (load w)=t := by
  obtain ⟨l,_,shape⟩ := (boundedLength_correct h).mp ok
  obtain ⟨w,len,eq⟩ := shape_exists t (by have hl := l.isLt; omega) shape
  exact ⟨w,by rw [len]; have hl := l.isLt; omega,eq⟩

/-- A semantic assignment extending a fallback outside the tape block. -/
noncomputable def encodeTape {B : Nat} (base : Nat) (t : Row B) (fallback : Assignment) : Assignment := by
  classical
  exact fun v => if h : ∃ p : Coord B × Fin 3, tapeId base p.1 p.2 = v then
    let p := Classical.choose h
    decide (p.2 = symbolIndex (t p.1))
  else fallback v

theorem encodeTape_matches {B : Nat} (base : Nat) (t : Row B) (fallback : Assignment) :
    TapeMatches (encodeTape base t fallback) base t := by
  intro i s
  have h : ∃ p : Coord B × Fin 3, tapeId base p.1 p.2 = tapeId base i s := ⟨(i,s),rfl⟩
  unfold encodeTape
  rw [dite_eq_left h]
  obtain ⟨hi,hs⟩ := tapeId_inj (Classical.choose_spec h)
  simp [hi,hs]

theorem encodeTape_outside {B : Nat} (base : Nat) (t : Row B) (fallback : Assignment)
    (i : Nat) (h : i < base ∨ base+tapeWidth B ≤ i) :
    encodeTape base t fallback i = fallback i := by
  have nh : ¬ ∃ p : Coord B × Fin 3, tapeId base p.1 p.2 = i := by
    rintro ⟨p,hp⟩
    have b := tapeId_bounds base p.1 p.2
    rw [hp] at b
    omega
  unfold encodeTape
  rw [dite_eq_right nh]

theorem tapeFormula_clauses (B base : Nat) :
    (tapeFormula B base).length = 10*W B := by
  have aux (ls : List (Coord B)) :
      (ls.flatMap (fun i => oneHot (tapeId base i))).length=10*ls.length := by
    induction ls with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.flatMap_cons,List.length_append,Clauses.oneHot_clauses,ih,List.length_cons]
      omega
  exact (aux (List.finRange (W B))).trans (by simp)

theorem lengthFormula_clauses (B base ell : Nat) :
    (lengthFormula B base ell).length = W B := by simp [lengthFormula]

theorem boundedLength_clauses (B tapeBase lenBase cap : Nat) :
    (boundedLength B tapeBase lenBase cap).length = (cap+1)*(cap+1)+1+(cap+1)*W B := by
  have aux (ls : List (Fin (cap+1))) :
      (ls.flatMap (fun l => Clauses.guardFormula [⟨lengthId lenBase l,true⟩]
        (lengthFormula B tapeBase l.val))).length=ls.length*W B := by
    induction ls with
    | nil => simp
    | cons i ls ih => simp [List.flatMap_cons,lengthFormula_clauses,ih,Nat.succ_mul,Nat.add_comm,Nat.add_mul]
  simp only [boundedLength,List.length_append,Clauses.oneHot_clauses,aux,List.length_finRange]

end PvsNP.TapeCNF
