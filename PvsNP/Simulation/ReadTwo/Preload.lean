import PvsNP.Simulation.ReadTwo.Stacks

/-! Explicit, charged initialization of stacks from either physical
read-only head. Scan to the right blank, rewind while pushing,
then restore that head to zero. Other stacks and the other
physical head are untouched. -/
set_option autoImplicit false
namespace PvsNP.Simulation.ReadTwo.Preload
open PvsNP.Simulation.Stacks (Store Row Plan Op row update zero empty)
open ReadTwo.Stacks (Program)
open Cells
variable {Q R : Type}

def active (cert : Bool) (x w : Bits) : Bits := if cert then w else x
def pos (cert : Bool) (i j : Int) : InputPos := if cert then (j,i) else (i,j)
def motion (cert : Bool) (d : Move) : InputMove := if cert then (.stay,d) else (d,.stay)
def symbol (cert : Bool) (s : ReadPair) : Symbol := if cert then s.2 else s.1

@[simp] theorem symbol_pos (cert : Bool) (x w : Bits) (i j : Int) :
    symbol cert (readInput x w (pos cert i j))=load (active cert x w) i := by
  cases cert <;> rfl

@[simp] theorem move_pos (cert : Bool) (d : Move) (i j : Int) :
    moveInput (motion cert d) (pos cert i j)=pos cert (d.apply i) j := by
  cases cert <;> rfl

def keep : Plan R := fun i => .copy i
@[simp] theorem keep_update (s : Store R) : update keep s=s := rfl

def pushPlan (sel : R → Bool) (enc : R → Bool → Symbol) (b : Bool) : Plan R :=
  fun i => if sel i then .cons (enc i b) i else .copy i

def suffix (sel : R → Bool) (enc : R → Bool → Symbol) (x : Bits)
    (k : Nat) (s : Store R) : Store R :=
  fun i n => if sel i then (x[k+n]?).bind (fun b => enc i b) else s i n

theorem suffix_end (sel : R → Bool) (enc : R → Bool → Symbol) (x : Bits)
    (s : Store R) (h : ∀ i,sel i=true → s i=empty) :
    suffix sel enc x x.length s=s := by
  funext i n
  unfold suffix
  split
  · rename_i hi
    rw [h i hi]
    simp [empty]
  · rfl

theorem suffix_push (sel : R → Bool) (enc : R → Bool → Symbol) (x : Bits)
    (s : Store R) (k : Nat) (b : Bool) (h : x[k]?=some b) :
    update (pushPlan sel enc b) (suffix sel enc x (k+1) s)=suffix sel enc x k s := by
  funext i n
  unfold update pushPlan suffix
  by_cases hi : sel i=true
  · simp only [hi,ite_true,Op.eval]
    cases n with
    | zero => simp [push,h]
    | succ n => simp [push,Nat.add_comm,Nat.add_left_comm]
  · simp [hi,Op.eval]

def prepend (m : Program Q R) (cert : Bool) (sel : R → Bool) (enc : R → Bool → Symbol) :
    Program (Bool ⊕ Q) R where
  start := .inl false
  table q a tops :=
    match q with
    | .inr u => (m.table u a tops).map id (fun (v,d,p) => (.inr v,d,p))
    | .inl false => match symbol cert a with
      | some _ => .inr (.inl false,motion cert .right,keep)
      | none => .inr (.inl true,motion cert .left,keep)
    | .inl true => match symbol cert a with
      | some b => .inr (.inl true,motion cert .left,pushPlan sel enc b)
      | none => .inr (.inr m.start,motion cert .right,keep)

theorem prepend_run (m : Program Q R) (cert : Bool) (sel : R → Bool) (enc : R → Bool → Symbol)
    (x w : Bits) (n : Nat) (q : Q) (i : InputPos) (s : Store R) :
    (prepend m cert sel enc).run x w n (.inr q) i s=m.run x w n q i s := by
  induction n generalizing q i s with
  | zero => rfl
  | succ n ih =>
    rw [Program.run,Program.run]
    simp only [prepend]
    cases m.table q (readInput x w i) (row s 0) with
    | inl b => rfl
    | inr t =>
      obtain ⟨u,d,p⟩ := t
      exact ih u (moveInput d i) (update p s)

theorem rewind (m : Program Q R) (cert : Bool) (sel : R → Bool) (enc : R → Bool → Symbol)
    (x w : Bits) (s : Store R) (j : Int) (fuel k : Nat) (hk : k≤(active cert x w).length) :
    (prepend m cert sel enc).run x w (k+1+fuel) (.inl true)
      (pos cert ((k:Int)-1) j) (suffix sel enc (active cert x w) k s)=
      m.run x w fuel m.start (pos cert 0 j) (suffix sel enc (active cert x w) 0 s) := by
  induction k with
  | zero =>
    rw [show 0+1+fuel=fuel+1 by omega,Program.run]
    simp only [prepend,symbol_pos]
    have e : load (active cert x w) (((0:Nat):Int)-1) = none := by simp [load]
    rw [e]
    simp only [move_pos,Move.apply,keep_update]
    rw [show ((0:Nat):Int)-1+1=0 by omega]
    exact prepend_run m cert sel enc x w fuel m.start _ _
  | succ k ih =>
    rw [show k+1+1+fuel=(k+1+fuel)+1 by omega,Program.run]
    simp only [prepend,symbol_pos]
    have hlt : k<(active cert x w).length := by omega
    have e : load (active cert x w) (((k+1:Nat):Int)-1)=some ((active cert x w)[k]'hlt) := by
      simp [load,hlt]
    rw [e]
    simp only [move_pos,Move.apply]
    rw [show ((k+1:Nat):Int)-1-1=(k:Int)-1 by omega]
    have val : (active cert x w)[k]?=some ((active cert x w)[k]'hlt) := List.getElem?_eq_getElem hlt
    rw [suffix_push sel enc _ s k _ val]
    exact ih (by omega)

theorem scan (m : Program Q R) (cert : Bool) (sel : R → Bool) (enc : R → Bool → Symbol)
    (x w : Bits) (s : Store R) (j : Int) (fuel k rem : Nat)
    (hk : k+rem=(active cert x w).length) :
    (prepend m cert sel enc).run x w (rem+1+fuel) (.inl false) (pos cert k j) s=
      (prepend m cert sel enc).run x w fuel (.inl true)
        (pos cert ((active cert x w).length-1 : Int) j) s := by
  induction rem generalizing k with
  | zero =>
    rw [show 0+1+fuel=fuel+1 by omega,Program.run]
    simp only [prepend,symbol_pos]
    have e : load (active cert x w) k=none := by
      simp [load,List.getElem?_eq_none (by omega : (active cert x w).length≤k)]
    rw [e]
    simp only [move_pos,Move.apply,keep_update]
    rw [show (k:Int)-1=((active cert x w).length:Int)-1 by omega]
  | succ rem ih =>
    rw [show rem+1+1+fuel=(rem+1+fuel)+1 by omega,Program.run]
    simp only [prepend,symbol_pos]
    have hlt : k<(active cert x w).length := by omega
    have e : load (active cert x w) k=some ((active cert x w)[k]'hlt) := by simp [load,hlt]
    rw [e]
    simp only [move_pos,Move.apply,keep_update]
    rw [show (k:Int)+1=((k+1:Nat):Int) by omega]
    exact ih (k+1) (by omega)

theorem load_run (m : Program Q R) (cert : Bool) (sel : R → Bool) (enc : R → Bool → Symbol)
    (x w : Bits) (s : Store R) (j : Int) (fuel : Nat)
    (h : ∀ i,sel i=true → s i=empty) :
    (prepend m cert sel enc).run x w (2*(active cert x w).length+2+fuel)
      (.inl false) (pos cert 0 j) s=
      m.run x w fuel m.start (pos cert 0 j) (suffix sel enc (active cert x w) 0 s) := by
  let n := (active cert x w).length
  rw [show 2*(active cert x w).length+2+fuel=n+1+(n+1+fuel) by dsimp [n]; omega]
  change (prepend m cert sel enc).run x w _ _ (pos cert ((0:Nat):Int) j) s = _
  rw [scan m cert sel enc x w s j (n+1+fuel) 0 n (by simp [n])]
  conv => lhs; rw [←suffix_end sel enc (active cert x w) s h]
  exact rewind m cert sel enc x w s j fuel n (Nat.le_refl _)

end PvsNP.Simulation.ReadTwo.Preload
