import PvsNP.Tree.Deterministic.Storage

/-! Segunda pasada. Cada instrucción del recorrido usa a lo sumo cuatro
    pasos, aunque las escrituras deban ocupar celdas intercaladas. -/
set_option autoImplicit false
namespace PvsNP.Tree.Deterministic
open State
open Lookup (Reads)

variable {x y z : Bits} {i : Int}

theorem triple {a b c : Bool} (hi : Reads (load x) i (a :: b :: c :: z)) :
    load x i = some a ∧ load x (i+1) = some b ∧ load x (i+1+1) = some c ∧
      Reads (load x) (i+1+1+1) z :=
  ⟨hi.head, hi.tail.head, hi.tail.tail.head, hi.tail.tail.tail⟩

theorem replay_push (b : Bool) (hi : Reads (load x) i (bits (.push b) ++ z))
    {t : Tape} {h : Int} {s : Bits} (a : Layout t h y.reverse s) (n : Nat) :
    run x (replay (agrees y.reverse s) .start) i h t (n+4) =
      run x (replay (agrees y.reverse (b :: s)) .start) (i+1+1+1) (h+1+1)
        (writeAt t (h+1) (agrees y.reverse s)) n := by
  obtain ⟨h1,h2,h3,_⟩ := triple hi
  rw [run_succ, h1]
  change run x (replay _ .zero) (i+1) h t (n+3) = _
  rw [run_succ, h2]
  change run x (replay _ .push) (i+1+1) h t (n+2) = _
  rw [run_succ, h3, a.here]
  change run x (store _ _) _ _ _ (n+1) = _
  rw [run_succ]
  rfl

theorem replay_back (b : Bool) (hi : Reads (load x) i (bits (.back b) ++ z))
    {t : Tape} {h : Int} {s : Bits} (a : Layout t h y.reverse s) (n : Nat) :
    ∃ j, Layout t j y.reverse s.tail ∧
      run x (replay (agrees y.reverse s) .start) i h t (n+4) =
        run x (replay (agrees y.reverse s.tail) .start) (i+1+1+1) j t n := by
  obtain ⟨h1,h2,h3,_⟩ := triple hi
  rw [run_succ, h1]
  simp only [delta, Bool.false_eq_true, ite_false, proceed, Move.apply]
  rw [run_succ, h2]
  simp only [delta, ite_true, proceed, Move.apply]
  rw [run_succ, h3]
  simp only [delta, proceed, Move.apply]
  rw [run_succ]
  cases s with
  | nil =>
    refine ⟨h, a, ?_⟩
    rw [a.empty]
    simp [delta, proceed, Move.apply, agrees]
  | cons v s =>
    refine ⟨h-1-1, a.pop, ?_⟩
    rw [a.parent]
    rfl

theorem replay_label (b : Bool) (hi : Reads (load x) i (bits (.label b) ++ z))
    {t : Tape} {h : Int} {s : Bits} (a : Layout t h y.reverse s) (n : Nat) :
    run x (replay (agrees y.reverse s) .start) i h t (n+3) =
      if b = true ∧ s = y then some true
      else run x (replay (agrees y.reverse s) .start) (i+1+1+1) h t n := by
  obtain ⟨h1,h2,h3,_⟩ := triple hi
  rw [run_succ, h1]
  change run x (replay _ .one) (i+1) h t (n+2) = _
  rw [run_succ, h2]
  change run x (replay _ .label) (i+1+1) h t (n+1) = _
  rw [run_succ, h3, a.here]
  simp only [delta, Bool.and_eq_true, beq_iff_eq, and_assoc, match_iff]
  split <;> rfl

def Responds (o : Option Bool) (p : Prop) : Prop :=
  ∃ b, o = some b ∧ (p ↔ b = true)

theorem replay_correct (ts : List Token) (b : Bool) (y : Bits) (n : Nat)
    (fuel : 4 * ts.length + 2 ≤ n)
    {s : Bits} {t : Tape} {h : Int} (a : Layout t h y.reverse s)
    (hi : Reads (load x) i (pack ts ++ (boundary b ++ y))) :
    Responds (run x (replay (agrees y.reverse s) .start) i h t n) (Found s y ts) := by
  induction ts generalizing s t i h n with
  | nil =>
    have e : n = (n-2)+1+1 := by simp at fuel; omega
    obtain ⟨h1,h2,_,_⟩ := triple hi
    rw [e, run_succ, h1]
    change Responds (run _ (replay _ .one) (i+1) h t (n-2+1)) _
    rw [run_succ, h2]
    exact ⟨false, rfl, by simp [Found]⟩
  | cons op ts ih =>
    rw [pack, List.append_assoc] at hi
    rw [List.length_cons] at fuel
    have next : Reads (load x) (i+1+1+1) (pack ts ++ (boundary b ++ y)) := by
      cases op <;> exact hi.tail.tail.tail
    cases op with
    | push v =>
      rw [show n = (n-4)+4 by omega, replay_push v hi a, Found]
      exact ih _ (by omega) (a.push v) next
    | back v =>
      obtain ⟨j, layout, eq⟩ := replay_back v hi a (n-4)
      rw [show n = (n-4)+4 by omega, eq, Found]
      exact ih _ (by omega) layout next
    | label v =>
      rw [show n = (n-3)+3 by omega, replay_label v hi a, Found]
      split
      · rename_i yes
        exact ⟨true, rfl, by simp [yes]⟩
      · rename_i no
        rw [or_iff_left no]
        exact ih _ (by omega) a next

end PvsNP.Tree.Deterministic
