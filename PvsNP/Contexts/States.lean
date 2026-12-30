import PvsNP.CutCapacity.Size

/-!
Verifier states reachable at an arbitrary internal cut. At a
literal boundary the head is at zero. The two nonfresh statuses
can be reproduced with a single index-zero literal, provided the
certificate is nonempty.
-/
set_option autoImplicit false
namespace PvsNP.Contexts
open CNF CutCapacity

def Valid (w : Bits) (p : Phase) (i : Int) : Prop :=
  match p with
  | .boundary s => i = 0 ∧ (s = .fresh ∨ w ≠ [])
  | .sign _ => i = 0
  | .index _ _ => 0 ≤ i
  | .back _ => -1 ≤ i ∧ i < w.length ∧ w ≠ []

theorem present {w : Bits} {i : Int} (pos : 0 ≤ i) (lt : i < w.length) :
    ∃ b, load w i = some b := by
  have ok : i.toNat < w.length := by omega
  exact ⟨w[i.toNat],by simp [load,show ¬i < 0 by omega,ok]⟩

theorem inside {w : Bits} {i : Int} {b : Bool} (e : load w i = some b) :
    0 ≤ i ∧ i < w.length ∧ w ≠ [] := by
  have pos : 0 ≤ i := by
    apply Int.le_of_not_gt
    intro h
    simp [load,h] at e
  have lt : i < w.length := by
    apply Int.lt_of_not_ge
    intro h
    simp [load,show ¬i < 0 by omega,List.getElem?_eq_none (by omega : w.length ≤ i.toNat)] at e
  exact ⟨pos,lt,by intro h; subst w; simp at lt; omega⟩

theorem blank_left {w : Bits} {i : Int} {sat : Bool} (h : Valid w (.back sat) i)
    (e : load w i = none) : i = -1 := by
  obtain ⟨lo,hi,_⟩ := h
  by_cases pos : 0 ≤ i
  · obtain ⟨b,hb⟩ := present pos hi
    rw [hb] at e
    contradiction
  · omega

theorem advance {w : Bits} {p p' : Phase} {i : Int} {d : Move} {a : Bool}
    (h : Valid w p i) (e : command p a (load w i) = some (p',d)) :
    Valid w p' (d.apply i) := by
  cases p with
  | boundary s =>
    obtain ⟨rfl,_⟩ := h
    simp only [command] at e
    split at e
    · cases e; rfl
    · split at e
      · cases e; exact ⟨rfl,.inl rfl⟩
      · contradiction
  | sign sat =>
    change i = 0 at h
    cases e
    change 0 ≤ i
    omega
  | index sat b =>
    change 0 ≤ i at h
    cases a with
    | true =>
      cases e
      change 0 ≤ i+1
      omega
    | false =>
      simp only [command,Bool.false_eq_true,ite_false] at e
      cases val : load w i with
      | none => simp [val] at e
      | some v =>
        rw [val] at e
        cases e
        obtain ⟨_,hi,ne⟩ := inside val
        change -1 ≤ i-1 ∧ i-1 < w.length ∧ w ≠ []
        exact ⟨by omega,by omega,ne⟩
  | back sat =>
    cases val : load w i with
    | none =>
      have pos := blank_left h val
      cases a with
      | true => simp [command,val] at e
      | false =>
        simp [command,val] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨by simp [Move.apply,pos],.inr h.2.2⟩
    | some v =>
      cases a with
      | false => simp [command,val] at e
      | true =>
        simp [command,val] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨lo,hi,ne⟩ := inside val
        change -1 ≤ i-1 ∧ i-1 < w.length ∧ w ≠ []
        exact ⟨by omega,by omega,ne⟩

/-- Equivalence at a valid literal boundary for every continuation. -/
def Boundary (x y : Bits) : Prop :=
  ∀ (w z : Bits) (s : Status), s = .fresh ∨ w ≠ [] →
    scan w (.boundary s) 0 (x ++ z) = scan w (.boundary s) 0 (y ++ z)

def lead (b : Bool) (x : Bits) := litCode ⟨0,b⟩ ++ x

theorem restore {x y : Bits} (both : ∀ b, Fresh (lead b x) (lead b y))
    (w z : Bits) (sat : Bool) (ne : w ≠ []) :
    scan w (.boundary (afterLiteral sat)) 0 (x ++ z) =
    scan w (.boundary (afterLiteral sat)) 0 (y ++ z) := by
  cases w with
  | nil => contradiction
  | cons a w =>
    let b := if sat then a else !a
    have eq := both b (a::w) z
    have sense : (satisfied .fresh || (a == b)) = sat := by cases a <;> cases sat <;> rfl
    rw [lead,lead,List.append_assoc,List.append_assoc,scan_literal,scan_literal] at eq
    simpa only [List.getElem?_cons_zero,sense] using eq

theorem at_boundary {x y : Bits} (base : Fresh x y)
    (both : ∀ b, Fresh (lead b x) (lead b y)) : Boundary x y := by
  intro w z s h
  cases s with
  | fresh => exact base w z
  | sat => exact restore both w z true (h.resolve_left (by decide))
  | unsat => exact restore both w z false (h.resolve_left (by decide))

end PvsNP.Contexts
