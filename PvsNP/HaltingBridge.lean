import PvsNP.Stabilization
import PvsNP.Lookup.Verifier

/-!
A clocked-totality reduction in exactly the existing machine model.
The input length supplies a finite simulation budget. If the simulated
machine halts on blank tapes inside that budget, the verifier deliberately
enters a nonhalting state. Otherwise it rejects at the end of its input.
-/
set_option autoImplicit false
namespace PvsNP.Criterion.HaltingBridge
open Lookup (Reads reads_load)

def embed {q : Nat} (s : Fin q) : Fin (q+1) := ⟨s.val, by omega⟩
def trap (q : Nat) : Fin (q+1) := ⟨q, by omega⟩

/-- Simulate one transition of m for each input symbol, ignoring both
simulated read-only tapes (they are blank in the source execution). -/
abbrev guarded (m : Machine) : Machine where
  q := m.q+1
  start := embed m.start
  transition := fun s a _ d =>
    if hs : s.val < m.q then
      match a with
      | none => .halt false
      | some _ =>
        match m.transition ⟨s.val,hs⟩ none none d with
        | .halt _ => .step (trap m.q) d .stay .stay .stay
        | .step u b _ _ k => .step (embed u) b .right .stay k
    else .step (trap m.q) d .stay .stay .stay

abbrev lift (m : Machine) (c : Config m.q) (input : Int) : Config (m.q+1) :=
  { state := embed c.state, input := input, head := c.head, work := c.work }

theorem trap_run (m : Machine) (x w : Bits) (fuel : Nat)
    (g : Config (m.q+1)) (h : g.state = trap m.q) :
    (guarded m).run x w fuel g = none := by
  induction fuel generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Machine.run]
    simp only [guarded, h, trap, Nat.lt_irrefl, dite_false]
    apply ih
    rfl

theorem bounded_simulation (m : Machine) (x w xs : Bits) (c : Config m.q)
    (i : Int) (extra : Nat) (rd : Reads (load x) i xs) :
    (guarded m).run x w (xs.length+1+extra) (lift m c i) =
      if (m.run [] [] xs.length c).isSome then none else some false := by
  induction xs generalizing c i with
  | nil =>
    have hb : load x i = none := rd.head
    rw [show ([] : Bits).length+1+extra = extra+1 by simp [Nat.add_comm ],Machine.run]
    simp [hb,Machine.run,embed,c.state.isLt]
  | cons a xs ih =>
    have hb : load x i = some a := rd.head
    have rdc : Reads (load x) (i+1) xs := rd.tail
    have blank (z : Int) : load [] z = none := by simp [load]
    rw [show (a::xs).length+1+extra = (xs.length+1+extra)+1 by simp; omega,
      Machine.run.eq_2 (guarded m), show (a::xs).length = xs.length+1 from rfl, Machine.run.eq_2 m, blank, blank]
    simp only [guarded, lift, hb, embed, c.state.isLt, dite_true]
    cases step : m.transition c.state none none (c.work c.head) with
    | halt b =>
      simp only [Option.isSome_some, ite_true]
      apply trap_run
      rfl
    | step u b di dj dk =>
      change (guarded m).run x w (xs.length+1+extra)
        (lift m (c.advance u b di dj dk) (i+1)) = _
      exact ih _ _ rdc

theorem eval_guarded (m : Machine) (x w : Bits) :
    (guarded m).eval x w (linear.atSize (x.length+w.length)) =
      if (m.eval [] [] x.length).isSome then none else some false := by
  rw [linear_at, show x.length+w.length+1 = x.length+1+w.length by omega]
  exact bounded_simulation m x w x {state:=m.start} 0 w.length (reads_load x)

/-- A fixed linear clock is total exactly when the original blank-input
machine never halts. The reduction uses just one additional control state. -/
theorem total_iff_no_blank_halt (m : Machine) :
    Total (guarded m) linear ↔ ∀ k, m.eval [] [] k = none := by
  constructor
  · intro total k
    obtain ⟨a,ha⟩ := total (List.replicate k false) []
    rw [eval_guarded, List.length_replicate] at ha
    cases e : m.eval [] [] k <;> simp_all
  · intro never x w
    exact ⟨false,by rw [eval_guarded,never]; rfl⟩

/-- Finite halting tests are exactly bounded blank-input simulations. -/
theorem haltOn_iff_no_blank_halt (m : Machine) (n : Nat) :
    HaltOn (guarded m) linear n ↔ m.eval [] [] n = none := by
  constructor
  · intro h
    have test := h (List.replicate n false)
      ((Prefix.mem_words _ _).mpr (by simp)) [] ((Prefix.mem_words _ _).mpr (by simp))
    rw [eval_guarded,List.length_replicate] at test
    cases e : m.eval [] [] n <;> simp_all
  · intro no x hx w _
    have len := (Prefix.mem_words _ _).mp hx
    have smaller : m.eval [] [] x.length = none := by
      cases e : m.eval [] [] x.length with
      | none => rfl
      | some a =>
        have yes := m.run_mono [] [] len _ a e
        change m.eval [] [] n = some a at yes
        rw [no] at yes
        contradiction
    rw [eval_guarded,smaller]
    rfl

/-- Any sound uniform horizon for s states at the linear clock must
bound the blank-tape halting time of every machine with fewer than s
states. Thus extracting such a horizon is a genuine computational task. -/
theorem horizon_bounds_blank_halting {s H : Nat}
    (cutoff : ∀ v ∈ Control.pool s, HaltOn v linear H → Total v linear)
    (m : Machine) (size : m.q+1 ≤ s) :
    (∀ k, m.eval [] [] k = none) ↔ m.eval [] [] H = none := by
  constructor
  · intro h; exact h H
  · intro no
    apply (total_iff_no_blank_halt m).mp
    exact cutoff (guarded m) ((Control.mem_pool _ _).mpr size)
      ((haltOn_iff_no_blank_halt m H).mpr no)

theorem finite_blank_halting_cutoff (s : Nat) :
    ∃ H, ∀ m : Machine, m.q+1 ≤ s →
      ((∃ k a, m.eval [] [] k = some a) ↔ ∃ a, m.eval [] [] H = some a) := by
  obtain ⟨H,cutoff⟩ := uniform_halt_horizon s linear
  refine ⟨H,fun m size => ?_⟩
  have sound := horizon_bounds_blank_halting
    (fun v hv => (cutoff v hv H (Nat.le_refl H)).mp) m size
  constructor
  · rintro ⟨k,a,ha⟩
    cases e : m.eval [] [] H with
    | some b => exact ⟨b,rfl⟩
    | none =>
      have bad := sound.mpr e k
      rw [ha] at bad
      contradiction
  · rintro ⟨a,ha⟩
    exact ⟨H,a,ha⟩

/-- The explicit executable reduction, parametrized by a proposed uniform
    horizon function. No such computable function is constructed here. -/
def decideBlank (bound : Nat → Nat) (m : Machine) : Bool :=
  (m.eval [] [] (bound (m.q+1))).isSome

theorem decideBlank_spec (bound : Nat → Nat)
    (sound : ∀ s, ∀ v ∈ Control.pool s,
      HaltOn v linear (bound s) → Total v linear) (m : Machine) :
    decideBlank bound m = true ↔ ∃ k a, m.eval [] [] k = some a := by
  have cut := horizon_bounds_blank_halting (sound (m.q+1)) m (Nat.le_refl _)
  unfold decideBlank
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,a,ha⟩
  · rintro ⟨k,a,ha⟩
    cases e : m.eval [] [] (bound (m.q+1)) with
    | some b => rfl
    | none =>
      have bad := cut.mpr e k
      rw [ha] at bad
      contradiction

private abbrev waitsTwo : Machine where
  q := 3
  start := 0
  transition := fun s _ _ d =>
    if h : s.val < 2 then .step ⟨s.val+1, by omega⟩ d .stay .stay .stay
    else .halt true

#guard (guarded waitsTwo).eval [false,false] [] 3 == some false
#guard (guarded waitsTwo).eval [false,false,false] [] 4 == none
#guard (guarded waitsTwo).eval [false,false,false] [true,true] 6 == none

end PvsNP.Criterion.HaltingBridge
