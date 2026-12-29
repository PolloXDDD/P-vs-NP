import PvsNP.Tree.Deterministic.Replay

/-! Número exacto de transiciones de la primera pasada y del rebobinado. -/
set_option autoImplicit false
namespace PvsNP.Tree.Deterministic
open State
open Lookup (Reads)

variable {x z : Bits} {i : Int} {h : Int} {t : Tape}

theorem skip_token (u : Token) (hi : Reads (load x) i (bits u ++ z)) (n : Nat) :
    run x beginInput i h t (n + 3) = run x beginInput (i+1+1+1) h t n := by
  cases u <;> obtain ⟨h1,h2,h3,_⟩ := triple hi <;>
    simp only [run_succ, h1, h2, h3, delta, Bool.false_eq_true, ite_false,
      ite_true, proceed, Move.apply]

theorem skip_pack (ts : List Token) (hi : Reads (load x) i (pack ts ++ z)) (n : Nat) :
    run x beginInput i h t (3*ts.length + n) =
      run x beginInput (i + 3 * (ts.length : Int)) h t n ∧
    Reads (load x) (i + 3 * (ts.length : Int)) z := by
  induction ts generalizing i with
  | nil => simp [pack] at hi; simpa using hi
  | cons u ts ih =>
    rw [pack, List.append_assoc] at hi
    have next : Reads (load x) (i+1+1+1) (pack ts ++ z) := by
      cases u <;> exact hi.tail.tail.tail
    rw [List.length_cons, show 3 * (ts.length+1) + n = 3*ts.length+n+3 by omega,
      skip_token u hi, show i + 3 * ((ts.length+1 : Nat) : Int) =
      i+1+1+1 + 3*(ts.length : Int) by omega]
    exact ih next

theorem skip_boundary (b : Bool) (hi : Reads (load x) i (boundary b ++ z)) (n : Nat) :
    run x beginInput i h t (n+3) = run x copy (i+1+1+1) h t n := by
  obtain ⟨h1,h2,h3,_⟩ := triple hi
  simp only [run_succ, h1, h2, h3, delta, ite_true, proceed, Move.apply]

theorem short_run (hi : Reads (load x) i z) (hz : z.length < 3) (n : Nat) :
    run x beginInput i h t (n+3) = some false := by
  match z with
  | [] =>
    rw [run_succ, hi.head]; rfl
  | [b] =>
    have h1 : load x i = some b := hi.head
    have h2 : load x (i+1) = none := hi.tail.head
    cases b <;> simp only [run_succ, h1, h2, delta, Bool.false_eq_true,
      ite_true, ite_false, proceed, Move.apply]
  | [a,b] =>
    have h1 : load x i = some a := hi.head
    have h2 : load x (i+1) = some b := hi.tail.head
    have h3 : load x (i+1+1) = none := hi.tail.tail.head
    cases a <;> cases b <;> simp only [run_succ, h1, h2, h3, delta,
      Bool.false_eq_true, ite_true, ite_false, proceed, Move.apply]
  | _ :: _ :: _ :: _ => simp at hz; omega

theorem copy_loop {q : Bits} (hi : Reads (load x) i z) (init : Copied t h q) (n : Nat) :
    ∃ (u : Tape) (j : Int), Copied u j (z.reverse ++ q) ∧
      run x copy i h t (2*z.length+n) = run x copy (i + (z.length : Int)) j u n := by
  induction z generalizing i h t q with
  | nil => exact ⟨t,h,init, by simp⟩
  | cons b z ih =>
    have next : Reads (load x) (i+1) z := hi.tail
    obtain ⟨u,j,mem,eq⟩ := ih next (init.add b)
    refine ⟨u,j,by simpa using mem, ?_⟩
    rw [List.length_cons, show 2*(z.length+1)+n = 2*z.length+n+2 by omega]
    rw [run_succ, hi.head]
    change run x gap (i+1) (h-1) (writeAt t h b) (2*z.length+n+1) = _
    rw [run_succ, show i+((z.length+1 : Nat) : Int) = i+1+(z.length : Int) by omega]
    exact eq

theorem rewind_loop (m : Nat) (hm : m ≤ x.length) (n : Nat) :
    run x rewind ((m : Int)-1) h t (m+1+n) =
      run x (replay true .start) 0 (h+1) t n := by
  induction m with
  | zero =>
    rw [show 0+1+n = n+1 by omega, run_succ]
    have neg : load x (((0 : Nat) : Int)-1) = none := by simp [load]
    rw [neg]
    simp [delta, proceed, Move.apply]
  | succ m ih =>
    have hm' : m < x.length := hm
    have cell : load x (m : Int) = some x[m] := by
      simp [load, show ¬ (m : Int) < 0 by omega, List.getElem?_eq_getElem hm']
    rw [show m+1+1+n = m+1+n+1 by omega,
      show ((m+1 : Nat) : Int)-1 = m by omega, run_succ, cell]
    exact ih (Nat.le_of_lt hm')

theorem rewind_all (x : Bits) (n : Nat) :
    run x copy x.length h t (x.length+2+n) =
      run x (replay true .start) 0 (h+1+1) t n := by
  have endCell : load x x.length = none := by simp [load]
  rw [show x.length+2+n = x.length+1+n+1 by omega, run_succ, endCell]
  exact rewind_loop x.length (Nat.le_refl _) n

end PvsNP.Tree.Deterministic
