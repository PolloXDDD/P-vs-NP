import PvsNP.BitLanguages
import PvsNP.FiniteCriterion

/-! What fails when one outer bound is varied at a time. -/
set_option autoImplicit false
namespace PvsNP.Uniformity
open BitLanguages Criterion
open Lookup (Reads reads_load)

/-- One state suffices to test for a 1 among the first |w| bits.
    The contents of w are irrelevant. -/
abbrev reader : Machine where
  q := 1
  start := 0
  transition := fun _ a w _ =>
    match a, w with
    | some true, some _ => .halt true
    | some false, some _ => .step 0 none .right .right .stay
    | _, _ => .halt false

theorem reader_run (x w xs ws : Bits) (c : Config 1)
    (hi : Reads (load x) c.input xs) (hw : Reads (load w) c.cert ws) :
    reader.run x w (xs.length + 1) c = some ((xs.take ws.length).contains true) := by
  induction xs generalizing ws c with
  | nil => rw [Machine.run, hi.head]; simp
  | cons b xs ih =>
    rw [Machine.run, hi.head, hw.head]
    cases ws with
    | nil => cases b <;> rfl
    | cons a ws =>
      cases b with
      | true => rfl
      | false => exact ih ws _ hi.tail hw.tail

theorem reader_eval (x w : Bits) :
    reader.eval x w (linear.atSize (x.length + w.length)) =
      some ((x.take w.length).contains true) := by
  rw [linear_at]
  exact reader.run_mono x w (n := x.length+1) (by omega) _ _
    (reader_run x w x w _ (reads_load x) (reads_load w))

def seen (i : Nat) : Language := fun x => true ∈ x.take i

theorem seen_iff (i : Nat) (x : Bits) : seen i x ↔ ∃ j < i, atBit j x := by
  constructor
  · intro h
    obtain ⟨j, hj, val⟩ := List.mem_iff_getElem.mp h
    rw [List.length_take] at hj
    refine ⟨j, by omega, List.getElem?_eq_some_iff.mpr ⟨by omega, ?_⟩⟩
    simpa using val
  · rintro ⟨j, hj, e⟩
    obtain ⟨jt, value⟩ := List.getElem?_eq_some_iff.mp e
    exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simpa using value⟩

theorem reader_verifies (i : Nat) : Verifies reader linear ⟨i,0⟩ (seen i) := by
  refine ⟨fun x w => ⟨_, reader_eval x w⟩, fun x => ?_⟩
  constructor
  · intro h
    refine ⟨List.replicate i false, by simp [Bound.atSize], ?_⟩
    rw [reader_eval, List.length_replicate]
    exact congrArg some (List.contains_iff_mem.mpr h)
  · rintro ⟨w, hw, yes⟩
    simp [Bound.atSize] at hw
    have h : seen w.length x :=
      List.contains_iff_mem.mp (Option.some.inj ((reader_eval x w).symm.trans yes))
    obtain ⟨j,hj,hx⟩ := (seen_iff _ _).mp h
    exact (seen_iff _ _).mpr ⟨j, by omega, hx⟩

theorem seen_oneBit (i j n : Nat) : seen i (oneBit j n) ↔ j < i := by
  simp [seen_iff, oneBit_spec]

theorem distinct_seen (i j : Nat) (h : SameTail (seen i) (seen j)) : i = j := by
  obtain ⟨n, hn⟩ := h
  have a := hn (oneBit i n) (by simp [oneBit]; omega)
  have b := hn (oneBit j n) (by simp [oneBit]; omega)
  simp only [seen_oneBit] at a b
  omega

/-- A decider that stores the number of remaining bits in its state. -/
abbrev checkFirst (i : Nat) : Machine where
  q := i+1
  start := ⟨i,Nat.lt_succ_self _⟩
  transition := fun s a _ _ =>
    if s.val = 0 then .halt false else
      match a with
      | none => .halt false
      | some true => .halt true
      | some false => .step ⟨s.val-1, by omega⟩ none .right .stay .stay

theorem check_run (i : Nat) (x y : Bits) (c : Config (i+1)) (hi : Reads (load x) c.input y) :
    (checkFirst i).run x [] (y.length+1) c = some ((y.take c.state.val).contains true) := by
  induction y generalizing c with
  | nil => rw [Machine.run, hi.head]; simp
  | cons a y ih =>
    rw [Machine.run, hi.head]
    cases e : c.state.val with
    | zero => simp [e]
    | succ j =>
      cases a with
      | true => simp [e]
      | false =>
        have lt : j < i+1 := by omega
        have h := ih (c.advance ⟨j,lt⟩ none .right .stay .stay) hi.tail
        simpa [e, Config.advance] using h

theorem seen_decides (i : Nat) : Decides (checkFirst i) linear (seen i) := by
  intro x
  rw [linear_at]
  exact ⟨_, check_run i x x {state := (checkFirst i).start} (reads_load _),
    List.contains_iff_mem.symm⟩

/-- With linear time and an empty certificate, allowing only the state count
    to grow suffices to pass every trial using a language in P. -/
theorem variable_states (r : Nat) :
    ∃ i t, InP (atBit i) ∧ Works (selector i).blind linear ⟨0,0⟩ r t := by
  obtain ⟨i, dec, _, fail⟩ := reversed_long_tests r
  obtain ⟨t,good⟩ := works_of_defeats (dec.verifies ⟨0,0⟩) fail
  exact ⟨i,t,⟨_,_,dec⟩,good⟩

/-- With one fixed table containing one state and a linear clock, varying
    only the CONSTANT certificate bound also suffices at every level. -/
theorem variable_certificate (r : Nat) :
    ∃ i t, InP (seen i) ∧ Works reader linear ⟨i,0⟩ r t := by
  obtain ⟨i, _, fail⟩ := family_outside_pool seen distinct_seen r (budget r)
  obtain ⟨t,good⟩ := works_of_defeats (reader_verifies i) ((defeats_iff _ _).mpr fail)
  exact ⟨i,t,⟨_,_,seen_decides i⟩,good⟩

end PvsNP.Uniformity
