import PvsNP.TimeSpace.Crossings

/-!
Replay diagonal computations on a crossed input. Only one of two
independent clocks advances at a time. When the active run crosses
the band, align it with the next recorded crossing of the other run.
The sum of their budgets therefore suffices for the crossed run.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open Locality

def Agrees (b : Band) (right : Bool) (x z : Bits) : Prop :=
  ∀ p : Int, b.inside right p = true → load x p = load z p

theorem replay (m : Machine) (b : Band) (s : Nat) (z : Bits) (v : Bool) (n : Nat)
    {t u : Nat} {x y : Bits} {right : Bool} {c d : Config m.q}
    (enough : t + u ≤ n) (ax : Agrees b right x z) (ay : Agrees b (!right) y z)
    (pc : b.inside right c.input = true) (pd : b.inside right d.input = true)
    (sc : Safe m x t s c) (sd : Safe m y u s d)
    (rx : m.run x [] t c = some v) (ry : m.run y [] u d = some v)
    (same : crossings m x b s t right c = crossings m y b s u right d) :
    m.run z [] n c = some v := by
  induction n generalizing t u x y right c d with
  | zero =>
    have : t = 0 := by omega
    simp [this,Machine.run] at rx
  | succ n ih =>
    cases t with
    | zero => simp [Machine.run] at rx
    | succ t =>
      rw [Machine.run] at rx ⊢
      rw [←ax _ pc]
      rw [crossings] at same
      cases step : act m x c with
      | halt w =>
        unfold act at step
        rw [step] at rx ⊢
        exact rx
      | step p a i j k =>
        let c' := c.advance p a i j k
        have sc' : Safe m x t s c' := sc.next step
        have step' := step
        unfold act at step'
        rw [step'] at rx ⊢
        change m.run x [] t c' = some v at rx
        change m.run z [] n c' = some v
        simp only [step] at same
        change (if b.inside right c'.input then crossings m x b s t right c'
          else mark s c' :: crossings m x b s t (!right) c') = _ at same
        split at same
        next stay =>
          exact ih (by omega : t + u ≤ n) ax ay stay pd sc' sd rx ry same
        next cross =>
          obtain ⟨atEntry,hc⟩ := Band.move i pc cross
          obtain ⟨r,lt,d',atEntry',hd,e,sd',ry',tail⟩ :=
            first_crossing pd sd ry same.symm
          rw [same_mark m z n sc'.here sd'.here (atEntry.trans atEntry'.symm) e.symm]
          exact ih (by omega : r + t ≤ n) ay (by simpa using ax) hd hc sd' sc' ry' rx tail

theorem agrees_left (left gap a b : Bits) :
    Agrees ⟨left.length,gap.length⟩ false (left ++ gap ++ a) (left ++ gap ++ b) := by
  intro p hp
  have h : p < ((left ++ gap).length : Int) := by
    simpa [List.length_append,Band.inside] using hp
  rw [load_before _ _ _ h,load_before _ _ _ h]

theorem agrees_right {left other : Bits} (len : left.length = other.length) (gap a : Bits) :
    Agrees ⟨left.length,gap.length⟩ true (other ++ gap ++ a) (left ++ gap ++ a) := by
  intro p hp
  rw [List.append_assoc,List.append_assoc left]
  exact (after_start len _ _ (by simpa [Band.inside] using hp)).symm

theorem replay_eval (m : Machine) {left other : Bits} (gap a b : Bits)
    (len : left.length = other.length) (pos : 0 < gap.length)
    {t u s : Nat} {v : Bool}
    (sx : Storage m (left ++ gap ++ a) t s) (sy : Storage m (other ++ gap ++ b) u s)
    (rx : m.eval (left ++ gap ++ a) [] t = some v)
    (ry : m.eval (other ++ gap ++ b) [] u = some v)
    (same : transcript m (left ++ gap ++ a) ⟨left.length,gap.length⟩ s t =
      transcript m (other ++ gap ++ b) ⟨left.length,gap.length⟩ s u) :
    m.eval (left ++ gap ++ b) [] (t+u) = some v :=
  replay m _ _ _ _ _ (Nat.le_refl _) (agrees_left _ _ _ _) (agrees_right len _ _)
    (Band.begin_left _ pos) (Band.begin_left _ pos) sx sy rx ry same

end PvsNP.TimeSpace
