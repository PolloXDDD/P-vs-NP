import PvsNP.Simulation.Pairs

/-!
Any finite work alphabet reduces to the three physical symbols. Recursively
pairing cells gives a simple (deliberately generous) constant depending only
on the alphabet. Blanks must map to blank blocks, including at infinity.
-/
set_option autoImplicit false
namespace PvsNP.Simulation

def Block : Nat → Type
  | 0 => Symbol
  | n+1 => Block n × Block n

namespace Block

instance (n : Nat) : Listed (Block n) := by
  induction n with
  | zero => exact inferInstanceAs (Listed Symbol)
  | succ n ih => exact inferInstanceAs (Listed (Block n × Block n))

def fill (b : Symbol) : (n : Nat) → Block n
  | 0 => b
  | n+1 => (fill b n, fill b n)

theorem distinct (n : Nat) : fill none n ≠ fill (some true) n := by
  induction n with
  | zero => intro h; cases h
  | succ n ih => exact fun h => ih (congrArg (@Prod.fst (Block n) (Block n)) h)

variable {A : Type}

def mark [DecidableEq A] (blank a : A) : (xs : List A) → Block xs.length
  | [] => none
  | x::xs =>
    (fill (if a = x ∧ a ≠ blank then some true else none) xs.length, mark blank a xs)

open Classical in
noncomputable def read (blank : A) : (xs : List A) → Block xs.length → A
  | [], _ => blank
  | x::xs, (u,v) => if u = fill (some true) xs.length then x else read blank xs v

theorem mark_blank [DecidableEq A] (blank : A) (xs : List A) :
    mark blank blank xs = fill none xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mark, ne_eq, not_true_eq_false, and_false, ite_false, ih]
    rfl

theorem read_mark [DecidableEq A] (blank a : A) (xs : List A) (ha : a ∈ xs ∨ a = blank) :
    read blank xs (mark blank a xs) = a := by
  induction xs with
  | nil =>
    have h : a = blank := by simpa using ha
    exact h.symm
  | cons x xs ih =>
    rw [mark,read]
    by_cases h : a = x ∧ a ≠ blank
    · rw [ite_eq_left h, ite_eq_left rfl, h.1]
    · rw [ite_eq_right h, ite_eq_right (distinct _)]
      apply ih
      rw [List.mem_cons] at ha
      exact ha.elim (fun p => p.elim (fun e => .inr (Classical.byContradiction fun k => h ⟨e,k⟩)) Or.inl) Or.inr

theorem realize (n : Nat) {Q : Type} [Listed Q] (m : Wide Q (Block n))
    (blank : m.blank = fill none n) :
    ∃ t : Machine, ∀ (x w : Bits) (fuel : Nat),
      t.eval x w (4^n*fuel) = m.eval x fuel := by
  induction n generalizing Q with
  | zero =>
    let u : Wide Q Symbol := m
    refine ⟨u.binary, fun x w f => ?_⟩
    rw [Nat.pow_zero,Nat.one_mul]
    exact Wide.binary_eval u blank x w f
  | succ n ih =>
    let u : Wide Q (Block n × Block n) := m
    have h : u.blank = (fill none n, fill none n) := blank
    have hz : u.halve.blank = fill none n := congrArg Prod.fst h
    obtain ⟨t, ht⟩ := ih u.halve hz
    refine ⟨t,fun x w f => ?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,ht]
    exact Wide.halve_eval u _ h x f

end Block

/-- A single machine and a single constant work for all inputs, certificate
    tapes (ignored), and budgets, including the exhausted-budget result. -/
theorem Wide.realize {Q A : Type} [Listed Q] [Listed A] (m : Wide Q A) :
    ∃ (t : Machine) (k : Nat), 0 < k ∧ ∀ (x w : Bits) (fuel : Nat),
      t.eval x w (k*fuel) = m.eval x fuel := by
  classical
  let xs := Listed.all A
  let enc (a : A) := Block.mark m.blank a xs
  let dec := Block.read m.blank xs
  have inv (a : A) : dec (enc a) = a := Block.read_mark _ _ _ (.inl (Listed.covers a))
  obtain ⟨t,h⟩ := Block.realize xs.length (m.recode enc dec) (Block.mark_blank m.blank xs)
  refine ⟨t,4^xs.length,Nat.pow_pos (by decide),fun x w n => ?_⟩
  rw [h]
  exact m.recode_run enc dec inv x n m.init

end PvsNP.Simulation
