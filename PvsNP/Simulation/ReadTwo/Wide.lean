import PvsNP.Simulation.Wide

/-! Two independently moving read-only heads. The work alphabet
and exact query semantics are as in the original Wide machine;
the binary realization now preserves the actual certificate tape. -/
set_option autoImplicit false
namespace PvsNP.Simulation.ReadTwo

abbrev InputPos := Int × Int
abbrev InputMove := Move × Move
abbrev ReadPair := Symbol × Symbol

def readInput (x w : Bits) (p : InputPos) : ReadPair :=
  (load x p.1,load w p.2)

def moveInput (d : InputMove) (p : InputPos) : InputPos :=
  (d.1.apply p.1,d.2.apply p.2)

def stayInput : InputMove := (.stay,.stay)

@[simp] theorem stay_input (p : InputPos) : moveInput stayInput p=p := by
  cases p; rfl

open Cells

structure Point (Q A : Type) where
  state : Q
  pos : InputPos
  left : Cells A
  right : Cells A

variable {Q A B : Type}

def Point.next (c : Point Q A) (s : Q) (a : A) (i : InputMove) (d : Move) : Point Q A :=
  match d with
  | .left => ⟨s, moveInput i c.pos, pop c.left, push (c.left 0) (push a (pop c.right))⟩
  | .stay => ⟨s, moveInput i c.pos, c.left, push a (pop c.right)⟩
  | .right => ⟨s, moveInput i c.pos, push a c.left, pop c.right⟩

abbrev Table (Q A : Type) := Q → ReadPair → A → Bool ⊕ Q × A × InputMove × Move

structure Wide (Q A : Type) where
  start : Q
  blank : A
  table : Table Q A

namespace Wide

def run (m : Wide Q A) (x w : Bits) : Nat → Point Q A → Option Bool
  | 0, _ => none
  | n+1, c =>
    match m.table c.state (readInput x w c.pos) (c.right 0) with
    | .inl b => some b
    | .inr (s,a,i,d) => run m x w n (c.next s a i d)

def init (m : Wide Q A) : Point Q A :=
  ⟨m.start, (0,0), fun _ => m.blank, fun _ => m.blank⟩

def eval (m : Wide Q A) (x w : Bits) (n : Nat) : Option Bool := m.run x w n m.init

theorem mono (m : Wide Q A) (x w : Bits) {n t : Nat} (h : n ≤ t)
    (c : Point Q A) {b : Bool} (r : m.run x w n c = some b) : m.run x w t c = some b := by
  induction n generalizing t c with
  | zero => simp [run] at r
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [run] at r ⊢
      split at r
      · exact r
      · exact ih (Nat.le_of_succ_le_succ h) _ r

/-- A change of alphabet by an injection with a specified decoder. -/
def recode (m : Wide Q A) (enc : A → B) (dec : B → A) : Wide Q B where
  start := m.start
  blank := enc m.blank
  table q a b := (m.table q a (dec b)).map id fun (s,u,i,d) => (s,enc u,i,d)

def image (enc : A → B) (c : Point Q A) : Point Q B :=
  ⟨c.state, c.pos, enc ∘ c.left, enc ∘ c.right⟩

theorem image_next (enc : A → B) (c : Point Q A) (s : Q) (a : A) (i : InputMove) (d : Move) :
    image enc (c.next s a i d) = (image enc c).next s (enc a) i d := by
  cases d <;> simp only [Point.next, image, map_push] <;> rfl

theorem recode_run (m : Wide Q A) (enc : A → B) (dec : B → A)
    (inv : ∀ a, dec (enc a) = a) (x w : Bits) (n : Nat) (c : Point Q A) :
    (m.recode enc dec).run x w n (image enc c) = m.run x w n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run, run]
    simp only [recode, image, Function.comp_apply, inv]
    cases h : m.table c.state (readInput x w c.pos) (c.right 0) with
    | inl => rfl
    | inr p =>
      obtain ⟨s,a,i,d⟩ := p
      have h' := ih (c.next s a i d)
      rw [image_next] at h'
      exact h'

/-- Specialize a finite transition table to numerical control states. -/
@[reducible] noncomputable def binary [Listed Q] (m : Wide Q Symbol) : Machine where
  q := (Listed.all Q).length
  start := Listed.number m.start
  transition q a b z :=
    match m.table ((Listed.all Q).get q) (a,b) z with
    | .inl b => .halt b
    | .inr (s,u,i,d) => .step (Listed.number s) u i.1 i.2 d

noncomputable def view [Listed Q] (c : Config (Listed.all Q).length) : Point Q Symbol :=
  ⟨(Listed.all Q).get c.state, (c.input,c.cert), fun n => c.work (c.head - 1 - (n : Int)),
    fun n => c.work (c.head + (n : Int))⟩

theorem view_next [Listed Q] (c : Config (Listed.all Q).length)
    (s : Q) (a : Symbol) (i : InputMove) (d : Move) :
    view (c.advance (Listed.number s) a i.1 i.2 d) = (view c).next s a i d := by
  cases d <;> simp only [view, Config.advance, Point.next, Listed.get_number, Move.apply,moveInput]
  all_goals
    congr 1 <;> funext j <;> cases j with
    | zero => split <;> first | omega | rfl | (simp only [pop]; congr 1; omega)
    | succ j =>
      cases j <;> split <;> first | omega | rfl | (dsimp only [push,pop]; congr 1; omega)

theorem binary_run [Listed Q] (m : Wide Q Symbol) (x w : Bits)
    (n : Nat) (c : Config m.binary.q) :
    m.binary.run x w n c = m.run x w n (view c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Machine.run, run]
    simp only [binary, view, Int.natCast_zero, Int.add_zero,readInput]
    cases h : m.table ((Listed.all Q).get c.state) (load x c.input,load w c.cert) (c.work c.head) with
    | inl => rfl
    | inr p =>
      obtain ⟨s,u,i,d⟩ := p
      have h' := ih (c.advance (Listed.number s) u i.1 i.2 d)
      rw [view_next] at h'
      exact h'

theorem binary_eval [Listed Q] (m : Wide Q Symbol) (blank : m.blank = none)
    (x w : Bits) (n : Nat) :
    m.binary.eval x w n = m.eval x w n := by
  unfold Machine.eval eval
  rw [binary_run]
  have h : view (Q := Q) { state := m.binary.start } = m.init := by
    simp only [view, init, blank, Listed.get_number]
  rw [h]

end Wide
end PvsNP.Simulation.ReadTwo
