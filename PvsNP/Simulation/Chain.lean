import PvsNP.Simulation.VirtualTape

/-!
Connect two finite tables without treating their interface as an oracle.
The intermediate word is read by a virtual two-way head. The two extra
stacks live inside the same finite store as both phases.
-/
set_option autoImplicit false
namespace PvsNP.Simulation.Stacks

namespace Program
variable {Q R : Type}

def Ends (m : Program Q R) (x : Bits) (P : Bool → Store R → Prop)
    (n : Nat) (q : Q) (i : Int) (s : Store R) : Prop :=
  ∃ b v, m.run x n q i s = some b ∧ m.finish x n q i s = some v ∧ P b v

theorem ends_succ (m : Program Q R) (x : Bits) (P : Bool → Store R → Prop)
    (n : Nat) (q : Q) (i : Int) (s : Store R) :
    m.Ends x P (n+1) q i s ↔
    match m.table q (load x i) (row s 0) with
    | .inl b => P b s
    | .inr (u,d,p) => m.Ends x P n u (d.apply i) (update p s) := by
  unfold Ends
  rw [run,finish]
  cases m.table q (load x i) (row s 0) with
  | inl => simp
  | inr => rfl

theorem Ends.mono {m : Program Q R} {x : Bits} {P : Bool → Store R → Prop}
    {n t : Nat} {q : Q} {i : Int} {s : Store R}
    (h : m.Ends x P n q i s) (le : n ≤ t) : m.Ends x P t q i s := by
  obtain ⟨b,v,hb,hv,hP⟩ := h
  exact ⟨b,v,m.mono _ le _ _ _ hb,m.finish_mono _ le _ _ _ hv,hP⟩

theorem ends_answer (m : Program Q R) (x : Bits) (b : Bool) (n : Nat)
    (q : Q) (i : Int) (s : Store R) :
    m.Ends x (fun a _ => a=b) n q i s ↔ m.run x n q i s = some b := by
  induction n generalizing q i s with
  | zero => simp [Ends,run]
  | succ n ih =>
    rw [ends_succ,run]
    cases m.table q (load x i) (row s 0) <;> simp [ih]

theorem ends_store (m : Program Q R) (x : Bits) (P : Store R → Prop) (n : Nat)
    (q : Q) (i : Int) (s : Store R) :
    m.Ends x (fun _ v => P v) n q i s ↔ ∃ v, m.finish x n q i s = some v ∧ P v := by
  induction n generalizing q i s with
  | zero => simp [Ends,finish]
  | succ n ih =>
    rw [ends_succ,finish]
    cases m.table q (load x i) (row s 0) <;> simp [ih]

end Program

namespace Chain
open Virtual
variable {Q T R S : Type}

abbrev Reg (R S : Type) := R ⊕ S ⊕ Bool
abbrev State (Q T : Type) := Q ⊕ T × Symbol

def src (r : R) : Reg R S := .inl r
def dst (s : S) : Reg R S := .inr (.inl s)
def leg (b : Bool) : Reg R S := .inr (.inr b)

def front (p : Plan R) : Plan (Reg R S)
  | .inl r => (p r).rename src
  | .inr _ => .clear

def handoff (out : R) : Plan (Reg R S)
  | .inr (.inr true) => .drop (src out)
  | _ => .clear

def rear (p : Plan S) (d : Move) (a : Symbol) : Plan (Reg R S)
  | .inl _ => .clear
  | .inr (.inl s) => (p s).rename dst
  | .inr (.inr b) => ((slide d a) b).rename leg

def link (m : Program Q R) (out : R) (u : Program T S) :
    Program (State Q T) (Reg R S) where
  start := .inl m.start
  table
    | .inl q, a, r =>
      match m.table q a (r ∘ src) with
      | .inl _ => .inr (.inr (u.start,r (src out)),.stay,handoff out)
      | .inr (v,d,p) => .inr (.inl v,d,front p)
    | .inr (q,a), _, r =>
      match u.table q a (r ∘ dst) with
      | .inl b => .inl b
      | .inr (v,d,p) => .inr (.inr (v,next d a (r ∘ leg)),.stay,rear p d a)

theorem front_src (t : Store (Reg R S)) (p : Plan R) :
    update (front p) t ∘ src = update p (t ∘ src) := by
  funext i
  exact Op.eval_rename src t (p i)

theorem rear_dst (t : Store (Reg R S)) (p : Plan S) (d : Move) (a : Symbol) :
    update (rear p d a) t ∘ dst = update p (t ∘ dst) := by
  funext i
  exact Op.eval_rename dst t (p i)

theorem rear_leg (t : Store (Reg R S)) (p : Plan S) (d : Move) (a : Symbol) :
    update (rear p d a) t ∘ leg = update (slide d a) (t ∘ leg) := by
  funext i
  exact Op.eval_rename leg t (slide d a i)

theorem switch (t : Store (Reg R S)) (out : R) (y : Bits) (h : t (src out) = word y) :
    update (handoff out) t ∘ leg = sides (load y) 0 := by
  funext b
  cases b with
  | false => exact (input_left y).symm
  | true =>
    change Cells.pop (t (src out)) = _
    rw [h,input_right]

theorem project_row {U V : Type} (t : Store U) (f : V → U) :
    row t 0 ∘ f = row (t ∘ f) 0 := rfl

theorem second (m : Program Q R) (out : R) (u : Program T S) (x y : Bits)
    (P : Bool → Store S → Prop) (k : Nat) (q : T) (i j : Int) (t : Store (Reg R S))
    (legs : t ∘ leg = sides (load y) j)
    (h : u.Ends y P k q j (t ∘ dst)) :
    (link m out u).Ends x (fun b s => P b (s ∘ dst)) k (.inr (q,load y j)) i t := by
  induction k generalizing q j t with
  | zero => simp [Program.Ends,Program.run] at h
  | succ k ih =>
    rw [Program.ends_succ] at h ⊢
    simp only [link, project_row, legs, next_read]
    cases tableEq : u.table q (load y j) (row (t ∘ dst) 0) with
    | inl b => rw [tableEq] at h; exact h
    | inr step =>
      obtain ⟨v,d,p⟩ := step
      apply ih v (d.apply j) (update (rear p d (load y j)) t)
      · rw [rear_leg,legs,slide_read]
      · rw [rear_dst]
        rw [tableEq] at h
        exact h

theorem first (m : Program Q R) (out : R) (u : Program T S) (x y : Bits)
    (P : Bool → Store S → Prop) (n k : Nat) (q : Q) (i : Int) (t : Store (Reg R S))
    (v : Store R) (h : m.finish x n q i (t ∘ src) = some v) (printed : v out = word y)
    (h₂ : u.Ends y P k u.start 0 (zero S)) :
    (link m out u).Ends x (fun b s => P b (s ∘ dst)) (n+k) (.inl q) i t := by
  induction n generalizing q i t with
  | zero => simp [Program.finish] at h
  | succ n ih =>
    rw [Program.finish] at h
    rw [Nat.succ_add,Program.ends_succ]
    simp only [link, project_row]
    cases tableEq : m.table q (load x i) (row (t ∘ src) 0) with
    | inl b =>
      rw [tableEq] at h
      have e : t (src out) = word y := (congrFun (Option.some.inj h) out).trans printed
      have center : row t 0 (src out) = load y 0 := congrFun e 0
      rw [center]
      exact (second m out u x y P k u.start i 0 (update (handoff out) t)
        (switch t out y e) h₂).mono (Nat.le_add_left _ _)
    | inr step =>
      obtain ⟨s,d,p⟩ := step
      apply ih s (d.apply i) (update (front p) t)
      rw [front_src]
      rw [tableEq] at h
      exact h

/-- The first halt is replaced by the handoff. The second phase can
    cross either end of its virtual input and move back to the data. -/
theorem run (m : Program Q R) (out : R) (u : Program T S) (x y : Bits)
    (n k : Nat) (v : Store R) (h : m.finish x n m.start 0 (zero R) = some v)
    (printed : v out = word y) (b : Bool) (h₂ : u.eval y k = some b) :
    (link m out u).eval x (n+k) = some b := by
  exact ((link m out u).ends_answer _ _ _ _ _ _).mp
    (first m out u x y (fun a _ => a=b) n k _ 0 (zero _) v h printed
      ((u.ends_answer _ _ _ _ _ _).mpr h₂))

theorem finish (m : Program Q R) (out : R) (u : Program T S) (out₂ : S) (x y z : Bits)
    (n k : Nat) (v : Store R) (h : m.finish x n m.start 0 (zero R) = some v)
    (printed : v out = word y) (w : Store S) (h₂ : u.finish y k u.start 0 (zero S) = some w)
    (printed₂ : w out₂ = word z) :
    ∃ s, (link m out u).finish x (n+k) (link m out u).start 0 (zero _) = some s ∧
      s (dst out₂) = word z := by
  exact ((link m out u).ends_store _ (fun s => s (dst out₂) = word z) _ _ _ _).mp
    (first m out u x y (fun _ s => s out₂ = word z) n k _ 0 (zero _) v h printed
      ((u.ends_store _ _ _ _ _ _).mpr ⟨w,h₂,printed₂⟩))

end Chain
end PvsNP.Simulation.Stacks
