import PvsNP.TimeSpace.Replay
import PvsNP.Lookup.Family

/-!
Counting transcripts of bounded span. The alphabet size depends on
the finite control and work radius alone. Arrival times, head positions
and input lengths do not enter the alphabet.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open Locality

def alphabet (q s : Nat) : List (Mark q s) :=
  (List.finRange q).flatMap fun p => (windows s).map (p,·)

theorem mem_alphabet {q s : Nat} (a : Mark q s) : a ∈ alphabet q s :=
  List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,mem_windows _,rfl⟩⟩

theorem alphabet_length (q s : Nat) : (alphabet q s).length = q * 3^(2*s+1) := by
  rw [alphabet,Control.length_flat (n := 3^(2*s+1)) (by intro; simp [windows_length]),
    List.length_finRange]

def logs (q s : Nat) : Nat → List (List (Mark q s))
  | 0 => [[]]
  | n+1 => [] :: (logs q s n).flatMap fun l => (alphabet q s).map (· :: l)

theorem mem_logs {q s : Nat} (l : List (Mark q s)) (n : Nat) (len : l.length ≤ n) :
    l ∈ logs q s n := by
  induction n generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [logs,e]
  | succ n ih =>
    cases l with
    | nil => exact List.mem_cons_self ..
    | cons h t =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t,ih t (by simpa using len),
        List.mem_map.mpr ⟨h,mem_alphabet _,rfl⟩⟩)

def choices (q s : Nat) : Nat := q * 3^(2*s+1) + 1

theorem logs_length (q s n : Nat) : (logs q s n).length ≤ (choices q s)^n := by
  induction n with
  | zero => simp [logs]
  | succ n ih =>
    have pos : 1 ≤ (choices q s)^n := Nat.one_le_pow _ _ (by simp [choices])
    rw [logs,List.length_cons,Control.length_flat (n := q * 3^(2*s+1))
      (by intro; simp [alphabet_length]),Nat.pow_succ (choices q s) n]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ ih) pos)
      (by rw [show choices q s = q * 3^(2*s+1) + 1 from rfl, Nat.mul_add,Nat.mul_one]; exact Nat.le_refl _)

theorem unique_answer {m : Machine} {x : Bits} {t u : Nat} {a b : Bool}
    (left : m.eval x [] t = some a) (right : m.eval x [] u = some b) :
    a = b := by
  have hx := m.run_mono x [] (Nat.le_max_left t u) _ _ left
  have hy := m.run_mono x [] (Nat.le_max_right t u) _ _ right
  exact Option.some.inj (hx.symm.trans hy)

/-- Only diagonal words are charged time or space. One orientation
    of each crossed pair must have a different eventual answer. -/
theorem fooling {I : Type} (m : Machine) (ids : List I)
    (left right : I → Bits) (gap : Bits) (w T s : Nat) (v : Bool)
    (nd : ids.Nodup) (len : ∀ i ∈ ids, (left i).length = w)
    (pos : 0 < gap.length)
    (diag : ∀ i ∈ ids, Storage m (left i ++ gap ++ right i) T s ∧
      m.eval (left i ++ gap ++ right i) [] T = some v)
    (cross : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j →
      (∃ t, m.eval (left i ++ gap ++ right j) [] t = some (!v)) ∨
      (∃ t, m.eval (left j ++ gap ++ right i) [] t = some (!v))) :
    ids.length ≤ (choices m.q s)^(T/gap.length) := by
  let band : Band := ⟨w,gap.length⟩
  let code := fun i => transcript m (left i ++ gap ++ right i) band s T
  have splice (i : I) (hi : i ∈ ids) (j : I) (hj : j ∈ ids) (eq : code i = code j) :
      m.eval (left i ++ gap ++ right j) [] (T+T) = some v := by
    obtain ⟨si,ri⟩ := diag i hi
    obtain ⟨sj,rj⟩ := diag j hj
    apply replay_eval m gap _ _ ((len i hi).trans (len j hj).symm) pos si sj ri rj
    rw [len i hi]
    exact eq
  have unique : (ids.map code).Nodup := by
    apply Lookup.map_unique nd
    intro i hi j hj eq
    apply Classical.byContradiction
    intro ne
    have bad : v = !v := by
      rcases cross i hi j hj ne with ⟨_,h⟩ | ⟨_,h⟩
      · exact unique_answer (splice i hi j hj eq) h
      · exact unique_answer (splice j hj i hi eq.symm) h
    cases v <;> contradiction
  have sub : ids.map code ⊆ logs m.q s (T/gap.length) := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact mem_logs _ _ (transcript_length m _ band _ _ pos)
  simpa using Nat.le_trans (List.Nodup.length_le_of_subset unique sub)
    (logs_length m.q s (T/gap.length))

/-- A bit estimate for one message, including the end marker. -/
def message (q s : Nat) : Nat := q.log2 + 4*s + 4

theorem choices_bound (q s : Nat) : choices q s ≤ 2^(message q s) := by
  have mul := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_log2_self (n := q)))
    (Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) (2*s+1))
  rw [← Nat.pow_mul,← Nat.pow_add] at mul
  have pos := Nat.two_pow_pos (q.log2+1+2*(2*s+1))
  have e : message q s = (q.log2+1+2*(2*s+1))+1 := by unfold message; omega
  rw [e,Nat.pow_succ,choices]
  omega

theorem tradeoff {bits q s T g : Nat}
    (bound : 2^bits ≤ choices q s ^ (T/g)) : bits*g ≤ T * message q s := by
  have h := Nat.le_trans bound (Nat.pow_le_pow_left (choices_bound q s) _)
  rw [←Nat.pow_mul] at h
  have e : bits ≤ message q s * (T/g) :=
    Nat.le_of_not_gt fun bad => Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) bad) h
  calc
    _ ≤ message q s * (T/g) * g := Nat.mul_le_mul_right g e
    _ = (T/g * g) * message q s := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self T g)

end PvsNP.TimeSpace
