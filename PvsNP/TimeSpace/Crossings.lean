import PvsNP.TimeSpace.Space

/-!
Crossings of the common interval between two variable input blocks.
The right phase starts at the first position of the right block.
The left phase resumes just before the common interval. Absolute
arrival times are deliberately absent from the transcript.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open Locality

structure Band where
  start : Nat
  width : Nat

namespace Band

def inside (b : Band) (right : Bool) (p : Int) : Bool :=
  if right then decide (b.start ≤ p) else decide (p < (b.start : Int) + b.width)

def entry (b : Band) (right : Bool) : Int :=
  if right then (b.start : Int) + b.width else (b.start : Int) - 1

def spent (b : Band) (right : Bool) (p : Int) : Nat :=
  if right then ((b.start : Int) + b.width - 1 - p).toNat
  else (p - b.start).toNat

theorem move {b : Band} {right : Bool} {p : Int} (d : Move)
    (old : b.inside right p = true) (cross : b.inside right (d.apply p) ≠ true) :
    d.apply p = b.entry (!right) ∧ b.inside (!right) (d.apply p) = true := by
  have := move_bounds d p
  cases right <;> simp [inside,entry] at * <;> omega

theorem one_more (b : Band) (right : Bool) (p : Int) (d : Move) :
    b.spent right (d.apply p) ≤ b.spent right p + 1 := by
  have := move_bounds d p
  cases right <;> simp [spent] <;> omega

theorem pays {b : Band} {right : Bool} {p : Int} (d : Move)
    (cross : b.inside right (d.apply p) ≠ true) :
    b.width + b.spent (!right) (d.apply p) ≤ b.spent right p + 1 := by
  have := move_bounds d p
  cases right <;> simp [inside,spent] at * <;> omega

theorem begin_left (b : Band) (pos : 0 < b.width) : b.inside false 0 = true := by
  simp [inside]; omega

end Band

variable {m : Machine} {x : Bits} {b : Band} {s : Nat}

def crossings (m : Machine) (x : Bits) (b : Band) (s : Nat) :
    Nat → Bool → Config m.q → List (Mark m.q s)
  | 0, _, _ => []
  | t+1, right, c =>
    match act m x c with
    | .halt _ => []
    | .step p a i j k =>
      let d := c.advance p a i j k
      if b.inside right d.input then crossings m x b s t right d
      else mark s d :: crossings m x b s t (!right) d

theorem crossing_cost (m : Machine) (x : Bits) (b : Band) (s t : Nat)
    (right : Bool) (c : Config m.q) :
    (crossings m x b s t right c).length * b.width ≤ t + b.spent right c.input := by
  induction t generalizing right c with
  | zero => simp [crossings]
  | succ t ih =>
    rw [crossings]
    cases act m x c with
    | halt => simp
    | step p a i j k =>
      let d := c.advance p a i j k
      by_cases stay : b.inside right d.input = true
      · have bound := ih right d
        have more : b.spent right d.input ≤ b.spent right c.input + 1 :=
          b.one_more _ _ i
        simp only [d] at stay bound more
        simp only [stay,ite_true]
        omega
      · have bound := ih (!right) d
        have paid : b.width + b.spent (!right) d.input ≤ b.spent right c.input + 1 :=
          Band.pays i stay
        simp only [d] at stay bound paid
        simp only [stay,Bool.false_eq_true,ite_false,List.length_cons,Nat.succ_mul]
        omega

def transcript (m : Machine) (x : Bits) (b : Band) (s T : Nat) : List (Mark m.q s) :=
  crossings m x b s T false {state := m.start}

theorem transcript_length (m : Machine) (x : Bits) (b : Band) (s T : Nat)
    (pos : 0 < b.width) : (transcript m x b s T).length ≤ T / b.width := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  have h := crossing_cost m x b s T false {state := m.start}
  have zero : b.spent false 0 = 0 := by simp [Band.spent]
  rw [zero,Nat.add_zero] at h
  exact h

/-- An observed mark comes from an actual arrival at the opposite
    boundary. The remaining suffix of the run is still space bounded. -/
theorem first_crossing {c : Config m.q} {right v : Bool} {t : Nat}
    {u : Mark m.q s} {us : List (Mark m.q s)}
    (start : b.inside right c.input = true) (safe : Safe m x t s c)
    (run : m.run x [] t c = some v) (h : crossings m x b s t right c = u::us) :
    ∃ r, r < t ∧ ∃ d,
      d.input = b.entry (!right) ∧ b.inside (!right) d.input = true ∧
      mark s d = u ∧ Safe m x r s d ∧ m.run x [] r d = some v ∧
      crossings m x b s r (!right) d = us := by
  induction t generalizing c with
  | zero => simp [crossings] at h
  | succ t ih =>
    rw [crossings] at h
    rw [Machine.run] at run
    cases step : act m x c with
    | halt => simp [step] at h
    | step p a i j k =>
      let d := c.advance p a i j k
      have safe' : Safe m x t s d := safe.next step
      have run' : m.run x [] t d = some v := by
        unfold act at step
        rw [step] at run
        exact run
      by_cases stay : b.inside right d.input = true
      · simp only [d] at stay
        simp only [step,stay,ite_true] at h
        obtain ⟨r,hr,rest⟩ := ih stay safe' run' h
        exact ⟨r,by omega,rest⟩
      · obtain ⟨pos,begin'⟩ := Band.move i start stay
        simp only [d] at stay
        simp only [step,stay,Bool.false_eq_true,ite_false,List.cons.injEq] at h
        exact ⟨t,by omega,d,pos,begin',h.1,safe',run',h.2⟩

end PvsNP.TimeSpace
