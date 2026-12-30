import PvsNP.Observations

/-!
Splicing two computations at regular checkpoints. The two halves of
an input are separated by a common gap of length at least twice the
block duration. A block can inspect at most one variable half.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open Locality
variable {q : Nat}

def atTime (m : Machine) (x : Bits) (t : Nat) : Cut m.q :=
  cut m x t {state:=m.start}

def jump (m : Machine) (x : Bits) (n : Nat) : Cut m.q → Cut m.q
  | .halt b => .halt b
  | .live c => cut m x n c

theorem split_cut (m : Machine) (x : Bits) (t n : Nat) (c : Config m.q) :
    cut m x (t+n) c = jump m x n (cut m x t c) := by
  induction t generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih =>
    rw [Nat.succ_add,cut,cut]
    split <;> first | rfl | apply ih

theorem split_time (m : Machine) (x : Bits) (t n : Nat) :
    atTime m x (t+n) = jump m x n (atTime m x t) := split_cut m x t n _

theorem halt_iff (m : Machine) (x : Bits) (n : Nat) (b : Bool) (c : Config m.q) :
    cut m x n c = .halt b ↔ m.run x [] n c = some b := by
  induction n generalizing c with
  | zero => simp [cut,Machine.run]
  | succ n ih =>
    rw [cut,Machine.run]
    cases m.transition c.state (load x c.input) (load [] c.cert) (c.work c.head) <;> simp [ih]

theorem answer_iff (m : Machine) (x : Bits) (n : Nat) (b : Bool) :
    atTime m x n = .halt b ↔ m.eval x [] n = some b := halt_iff m x n b _

theorem local_cut (m : Machine) (x y : Bits) (n : Nat) (c : Config m.q)
    (same : Close n (load x) (load y) c.input c.input) :
    cut m x n c = cut m y n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [cut,cut,same.here]
    split
    · rfl
    · exact ih _ (same.shift _)

theorem after_start {x y : Bits} (len : x.length = y.length) (suffix : Bits)
    (z : Int) (h : x.length ≤ z) : load (x++suffix) z = load (y++suffix) z := by
  unfold load
  rw [List.getElem?_append_right (by omega : x.length ≤ z.toNat),
    List.getElem?_append_right (by omega : y.length ≤ z.toNat),len]

/-- For every incoming position, one of the two original inputs looks
    identical to the mixed input throughout the entire block. -/
theorem local_mix (u v a b gap : Bits) (len : u.length=v.length)
    {n : Nat} (room : 2*n ≤ gap.length) (i : Int) :
    Close n (load (u++gap++b)) (load (u++gap++a)) i i ∨
    Close n (load (u++gap++b)) (load (v++gap++b)) i i := by
  by_cases h : i < (u.length : Int) + n
  · left
    intro z _ hz
    have h' : i+z < ((u++gap).length : Int) := by rw [List.length_append]; omega
    rw [load_before _ _ _ h',load_before _ _ _ h']
  · right
    intro z hz _
    rw [List.append_assoc,List.append_assoc v]
    exact after_start len _ _ (by omega)

theorem block_mix (m : Machine) (u v a b gap : Bits) (len : u.length=v.length)
    (t n : Nat) (room : 2*n ≤ gap.length)
    (left : atTime m (u++gap++b) t = atTime m (u++gap++a) t)
    (right : atTime m (u++gap++a) t = atTime m (v++gap++b) t)
    (atEnd : atTime m (u++gap++a) (t+n) = atTime m (v++gap++b) (t+n)) :
    atTime m (u++gap++b) (t+n) = atTime m (u++gap++a) (t+n) := by
  rw [split_time,split_time] at atEnd ⊢
  rw [← left] at atEnd ⊢
  cases c : atTime m (u++gap++b) t with
  | halt => rfl
  | live p =>
    rcases local_mix u v a b gap len room p.input with same | same
    · exact local_cut m _ _ _ p same
    · rw [← right,← left,c] at atEnd
      exact (local_cut m _ _ _ p same).trans atEnd.symm

/-- Equality at the positive multiples of g and at the final time T
    permits the complete splicing argument, including a partial last block. -/
theorem mix (m : Machine) (u v a b gap : Bits) (len : u.length=v.length)
    (T g : Nat) (pos : 0<g) (room : 2*g ≤ gap.length)
    (agree : ∀ j, 0<j → j*g ≤ T →
      atTime m (u++gap++a) (j*g) = atTime m (v++gap++b) (j*g))
    (endEq : atTime m (u++gap++a) T = atTime m (v++gap++b) T) :
    atTime m (u++gap++b) T = atTime m (u++gap++a) T := by
  have uniform (j : Nat) (h : j*g ≤ T) :
      atTime m (u++gap++a) (j*g) = atTime m (v++gap++b) (j*g) := by
    cases j with
    | zero => rw [Nat.zero_mul]; rfl
    | succ j => exact agree _ (by omega) h
  have checkpoints (j : Nat) (h : j*g ≤ T) :
      atTime m (u++gap++b) (j*g) = atTime m (u++gap++a) (j*g) := by
    induction j with
    | zero => rw [Nat.zero_mul]; rfl
    | succ j ih =>
      have e := uniform (j+1) h
      rw [Nat.succ_mul] at h e ⊢
      exact block_mix m u v a b gap len _ _ room (ih (by omega)) (uniform j (by omega)) e
  have last := Nat.div_mul_le_self T g
  have rem := Nat.mod_lt T pos
  have eq : T/g*g + T%g = T := by rw [Nat.mul_comm,Nat.div_add_mod]
  rw [← eq] at endEq ⊢
  exact block_mix m u v a b gap len _ _ (by omega) (checkpoints _ last) (uniform _ last) endEq

end PvsNP.TimeSpace
