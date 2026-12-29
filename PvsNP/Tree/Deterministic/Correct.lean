import PvsNP.Tree.Deterministic.FirstPass
import PvsNP.Tree.LowerBound

/-! Decisión sin certificado con la misma cinta de trabajo y el mismo
    alfabeto que en la cota inferior. -/
set_option autoImplicit false
namespace PvsNP.Tree.Deterministic
open State
open Lookup (Reads reads_load)

def bound : Bound := ⟨4, 1⟩

theorem eval_well_formed (ts : List Token) (b : Bool) (y x : Bits)
    (hx : x = pack ts ++ (boundary b ++ y)) :
    Answers machine x (3*ts.length + ((2*y.length + (x.length + 2 + (4*ts.length + 2))) + 3)) := by
  have hi : Reads (load x) 0 (pack ts ++ (boundary b ++ y)) := hx ▸ reads_load _
  let fuel := 4*ts.length + 2
  obtain ⟨first, next⟩ := skip_pack (t := fun _ => none) (h := 0) ts hi
    (2*y.length + (x.length + 2 + fuel) + 3)
  rw [skip_boundary b next] at first
  obtain ⟨mem, pos, layout, eq⟩ := copy_loop (z := y) next.tail.tail.tail blank
    (x.length + 2 + fuel)
  have len : x.length = 3*ts.length + (3 + y.length) := by
    rw [hx, List.length_append, pack_length, List.length_append]; rfl
  rw [eq, show (0 : Int)+3*ts.length+1+1+1+y.length = (x.length : Int) by omega,
    rewind_all] at first
  rw [List.append_nil] at layout
  have ans := replay_correct ts b y fuel (Nat.le_refl _) layout.root hi
  have meaning : language x ↔ Found [] y ts := by
    rw [hx]; exact accept_iff_found ts [] y b
  obtain ⟨v,hv,ok⟩ := ans
  exact ⟨v, first.trans hv, meaning.trans ok⟩

theorem eval_missing (ts : List Token) (z x : Bits)
    (hz : z.length < 3) (hx : x = pack ts ++ z) :
    Answers machine x (3*ts.length+3) := by
  have hi : Reads (load x) 0 (pack ts ++ z) := hx ▸ reads_load _
  obtain ⟨first, next⟩ := skip_pack (t := fun _ => none) (h := 0) ts hi 3
  have no : ¬ language x := by rw [hx]; exact missing_boundary ts [] z hz
  exact ⟨false, first.trans (short_run next hz 0), by simp [no]⟩

/-- La primera pasada, copia, rebobinado y segunda pasada caben en este
    presupuesto para toda palabra binaria, válida o no. -/
theorem time_bound (x : Bits) : Answers machine x (max 3 (10*x.length/3)) := by
  rcases split_input x with ⟨ts,b,y,hx⟩ | ⟨ts,z,hz,hx⟩
  · have len : x.length = 3*ts.length + (3+y.length) := by
      rw [hx, List.length_append, pack_length, List.length_append]; rfl
    exact (eval_well_formed ts b y x hx).mono (by omega)
  · have len : x.length = 3*ts.length + z.length := by
      rw [hx, List.length_append, pack_length]
    exact (eval_missing ts z x hz hx).mono (by by_cases h : ts.length = 0 <;> omega)

theorem decides : Decides machine bound language := by
  intro x
  exact (time_bound x).mono (by simp [bound, Bound.atSize]; omega)

theorem in_p : InP language := ⟨machine, bound, decides⟩

/-- El mismo lenguaje satisface la cota inferior estricta y pertenece a P. -/
theorem lower_bound_inside_p :
    InP language ∧ InNP language ∧
    ∀ m : Machine, ∀ n₀, ∃ x : Bits, n₀ ≤ x.length ∧
      ¬ Answers m x (x.length + x.length / 128) :=
  ⟨in_p, in_np, infinitely_often⟩

end PvsNP.Tree.Deterministic
