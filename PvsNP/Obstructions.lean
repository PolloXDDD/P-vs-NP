import PvsNP.Cofinite
import PvsNP.Diagonal

/-!
Al combinar el argumento de compacidad con la reparación de errores finitos,
se pueden exigir obstrucciones por encima de cualquier longitud elegida.
-/
set_option autoImplicit false
namespace PvsNP

def LongTests (L : Language) (r n : Nat) : Prop :=
  ∃ xs : List Bits, xs.length ≤ (Control.pool r).length ∧
    (∀ x ∈ xs, n < x.length) ∧ Misses L r (budget r) xs

def Defeats (L : Language) (r : Nat) : Prop :=
  ∀ n, LongTests L r n

theorem defeats_iff (L : Language) (r : Nat) :
    Defeats L r ↔ ∀ m : Machine, m.q ≤ r → ∀ n, ¬ TailDecides m (budget r) L n := by
  constructor
  · intro h m hm n tail
    obtain ⟨xs, _, long, miss⟩ := h n
    obtain ⟨x, hx, no⟩ := miss m hm
    exact no (tail x (long x hx))
  · intro h n
    let Word := {x : Bits // n < x.length}
    have fail (m : Machine) (hm : m ∈ Control.pool r) :
        ∃ x : Word, ¬ CorrectAt m (budget r) L x.val := by
      apply Classical.not_forall.mp
      exact fun ok => h m ((Control.mem_pool r m).mp hm) n fun x hx => ok ⟨x, hx⟩
    obtain ⟨ts, bound, miss⟩ := finite_obstruction (Control.pool r)
      (fun (m : Machine) (x : Word) => CorrectAt m (budget r) L x.val) fail
    refine ⟨ts.map Subtype.val, by simpa using bound, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact u.property
    · intro m hm
      obtain ⟨x, hx, bad⟩ := miss m ((Control.mem_pool r m).mpr hm)
      exact ⟨x.val, List.mem_map.mpr ⟨x, hx, rfl⟩, bad⟩

theorem outside_iff_defeats (L : Language) : ¬ InP L ↔ ∀ r, Defeats L r := by
  constructor
  · intro no r
    exact (defeats_iff L r).mpr fun _ _ _ tail => no tail.inP
  · intro all h
    obtain ⟨r, m, hm, ok⟩ := (inP_iff_restricted L).mp h
    exact (defeats_iff L r).mp (all r) m hm 0 fun x _ => ok x

/-- El verificador y el lenguaje se fijan ANTES de variar las dos cotas. -/
theorem separation_iff_long_tests :
    ¬ PEqualsNP ↔ ∃ L, InNP L ∧ ∀ r n, LongTests L r n := by
  change ¬ PEqualsNP ↔ ∃ L, InNP L ∧ ∀ r, Defeats L r
  simp only [← outside_iff_defeats]
  constructor
  · intro h
    apply Classical.byContradiction
    intro contra
    exact h fun L => ⟨p_subset_np, fun np => Classical.byContradiction fun hp =>
      contra ⟨L, np, hp⟩⟩
  · rintro ⟨L, np, hp⟩ eq
    exact hp ((eq L).mpr np)

def replacePrefix (L K : Language) (n : Nat) : Language :=
  fun x => if x.length ≤ n then K x else L x

theorem replacePrefix_tail (L K : Language) (n : Nat) :
    SameTail L (replacePrefix L K n) :=
  ⟨n, fun x hx => by simp [replacePrefix, Nat.not_le_of_lt hx]⟩

/-- Si hay un separador, hay uno que coincide con cualquier tabla finita. -/
theorem separation_iff_dense :
    ¬ PEqualsNP ↔ ∀ (K : Language) (n : Nat),
      ∃ L, InNP L ∧ ¬ InP L ∧ ∀ x : Bits, x.length ≤ n → (L x ↔ K x) := by
  constructor
  · intro h K n
    obtain ⟨L, np, miss⟩ := separation_iff_long_tests.mp h
    have tail := replacePrefix_tail L K n
    exact ⟨_, tail.inNP_iff.mp np, fun hp =>
      (outside_iff_defeats L).mpr miss (tail.inP_iff.mpr hp),
      fun x hx => by simp [replacePrefix, hx]⟩
  · intro h eq
    obtain ⟨L, np, no, _⟩ := h (fun _ => False) 0
    exact no ((eq L).mpr np)

theorem both_sides_dense (K : Language) (n : Nat) :
    (∃ L, InP L ∧ ∀ x : Bits, x.length ≤ n → (L x ↔ K x)) ∧
    (∃ L, ¬ InP L ∧ ∀ x : Bits, x.length ≤ n → (L x ↔ K x)) := by
  have tail := replacePrefix_tail Diagonal.language K n
  exact ⟨⟨_, Prefix.truncate_in_p K n, fun x hx => by simp [Prefix.truncate, hx]⟩,
    ⟨_, fun hp => Diagonal.outside_p (tail.inP_iff.mpr hp),
      fun x hx => by simp [replacePrefix, hx]⟩⟩

end PvsNP
