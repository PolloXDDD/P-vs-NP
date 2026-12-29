import PvsNP.Lookup.Family

/-!
Límite del recuento usado en este repositorio. Se distingue la cota
numérica del número real de vistas alcanzables.
-/
set_option autoImplicit false
namespace PvsNP.Locality

/-- Con t ≤ 6r, la cota bruta ya permite tantas vistas como prefijos
    binarios de longitud t. Se usa 2^6 ≤ 3^4. -/
theorem capacity_saturated (q t r : Nat) (hq : 1 ≤ q) (h : t ≤ 6*r) :
    2^t ≤ capacity q t r := by
  have basic : (2^6)^r ≤ (3^4)^r := Nat.pow_le_pow_left (by decide) r
  rw [← Nat.pow_mul, ← Nat.pow_mul] at basic
  calc
    2^t ≤ 2^(6*r) := Nat.pow_le_pow_right (by decide) h
    _ ≤ 3^(4*r) := basic
    _ ≤ 3^(4*r+2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (2*t+1) * 3^(4*r+2) := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ q * ((2*t+1) * 3^(4*r+2)) := Nat.le_mul_of_pos_left _ hq
    _ ≤ capacity q t r := Nat.le_add_left _ _

theorem counting_requires_short_suffix (m : Machine) {xs : List Bits} {t r : Nat}
    (distinct : xs.Nodup) (size : ∀ x ∈ xs, x.length = t)
    (collision : capacity m.q t r < xs.length) : 6*r < t := by
  have sub : xs ⊆ Lookup.vectors t :=
    fun x hx => (Lookup.mem_vectors x t).mpr (size x hx)
  have upper := distinct.length_le_of_subset sub
  rw [Lookup.vectors_length] at upper
  have pos := m.start.isLt
  apply Nat.lt_of_not_ge
  intro h
  have low := capacity_saturated m.q t r (by omega) h
  omega

/-- Si el tiempo es al menos 7/6 de la longitud total, el contraste
    entre la cota de vistas y el número de prefijos no da contradicción. -/
theorem no_counting_contradiction (m : Machine) {xs : List Bits} {t r d : Nat}
    (distinct : xs.Nodup) (size : ∀ x ∈ xs, x.length = t)
    (clock : 7 * (t+d) ≤ 6 * (t+r)) :
    xs.length ≤ capacity m.q t r := by
  apply Nat.le_of_not_gt
  intro h
  have := counting_requires_short_suffix m distinct size h
  omega

/-- Una máquina total de dos estados avanza una posición cada dos pasos
    y rechaza al llegar al blanco. -/
abbrev halfSpeed : Machine where
  q := 2
  start := 0
  transition := fun s a _ _ => match a with
    | none => .halt false
    | some _ => if s = 0 then .step 1 none .stay .stay .stay
                else .step 0 none .right .stay .stay

theorem read_symbol (x : Bits) (i : Int) (lo : 0 ≤ i) (hi : i < x.length) :
    ∃ b, load x i = some b := by
  have h : i.toNat < x.length := by omega
  exact ⟨x[i.toNat], by simp [load, show ¬ i < 0 by omega, h]⟩

theorem half_cut (x : Bits) (n : Nat) (c : Config 2) (lo : 0 ≤ c.input)
    (hi : c.input + n ≤ (x.length : Int)) :
    ∃ d : Config 2, cut halfSpeed x n c = .live d ∧
      d.input = c.input + ((n + c.state.val : Nat) : Int) / 2 := by
  induction n generalizing c with
  | zero =>
    have := c.state.isLt
    exact ⟨c, rfl, by omega⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := read_symbol x c.input lo (by omega)
    rw [cut, hb]
    by_cases hs : c.state = 0
    · let e := c.advance 1 none .stay .stay .stay
      have he : e.input = c.input := rfl
      obtain ⟨d, hd, pos⟩ := ih e (by omega) (by omega)
      have one : e.state.val = 1 := rfl
      have zero : c.state.val = 0 := by rw [hs]; rfl
      refine ⟨d, ?_, by omega⟩
      rw [hs]
      exact hd
    · let e := c.advance 0 none .right .stay .stay
      have he : e.input = c.input + 1 := rfl
      obtain ⟨d, hd, pos⟩ := ih e (by omega) (by omega)
      have zero : e.state.val = 0 := rfl
      have one : c.state.val = 1 := by omega
      refine ⟨d, ?_, by omega⟩
      simp only [hs, ite_false]
      exact hd

theorem half_run (x : Bits) (n : Nat) (c : Config 2)
    (hs : c.state = 0) (lo : 0 ≤ c.input) (hi : c.input + n = (x.length : Int)) :
    halfSpeed.run x [] (2*n+1) c = some false := by
  induction n generalizing c with
  | zero =>
    have h : load x c.input = none := by
      rw [show c.input = (x.length : Int) by omega]; simp [load]
    rw [Machine.run, h]
  | succ n ih =>
    obtain ⟨b,hb⟩ := read_symbol x c.input lo (by omega)
    let e := c.advance 1 none .stay .stay .stay
    let d := e.advance 0 none .right .stay .stay
    have p : d.input = c.input+1 := rfl
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, Machine.run, hs, hb]
    change halfSpeed.run x [] (2*n+1+1) e = _
    rw [Machine.run, show load x e.input = some b from hb]
    exact ih d rfl (by omega) (by omega)

theorem half_decides : Decides halfSpeed ⟨2,1⟩ (fun _ => False) := by
  intro x
  exact ⟨false, halfSpeed.run_mono x [] (n := 2*x.length+1)
    (by simp [Bound.atSize]; omega) _ _ (half_run x x.length _ rfl (by simp) (by simp)),
    by simp⟩

theorem middle (x : Bits) :
    ∃ d : Config 2, afterPrefix halfSpeed x = .live d ∧ d.input = (x.length : Int) / 2 := by
  obtain ⟨d,hd,pos⟩ := half_cut x x.length { state := 0 } (by simp) (by simp)
  exact ⟨d,hd,by simpa using pos⟩

/-- Incluso contando únicamente vistas alcanzables, esta máquina conserva
    una vista diferente por prefijo una vez que el radio cubre media entrada. -/
theorem half_view_injective {x y : Bits} {r : Nat} (len : x.length = y.length)
    (enough : x.length ≤ 2*r+1) (same : observe halfSpeed r x = observe halfSpeed r y) :
    x = y := by
  obtain ⟨c,hc,pc⟩ := middle x
  obtain ⟨d,hd,pd⟩ := middle y
  unfold observe at same
  rw [hc, hd] at same
  have h := (View.live.inj same).2.2.1
  have close := close_of_window h
  apply List.ext_getElem len
  intro i ix iy
  have see := close ((i : Int) - c.input) (by omega) (by omega)
  rw [show c.input + ((i : Int) - c.input) = i by omega,
    show d.input + ((i : Int) - c.input) = i by omega] at see
  simpa [load, show ¬ (i : Int) < 0 by omega, ix, iy] using see

end PvsNP.Locality
