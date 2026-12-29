import PvsNP.Obstructions

/-!
Una caracterización en dos pasos. Al nivel r se comprueba únicamente la
parada del verificador sobre un conjunto finito, y se permite elegir una
tabla de verificación distinta para cada nivel. Las cotas externas s, p, b
permanecen fijas. El predicado interior es decidible.
-/
set_option autoImplicit false
namespace PvsNP.Criterion

theorem le_max {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Dentro de una lista finita algún candidato sirve para niveles
    arbitrariamente altos, aunque no se haya elegido siempre el mismo. -/
theorem cofinal {α : Type} (pool : List α) (works : α → Nat → Prop)
    (h : ∀ n, ∃ a ∈ pool, works a n) :
    ∃ a ∈ pool, ∀ n, ∃ r, n ≤ r ∧ works a r := by
  apply finite_compactness pool (fun a n => ∃ r, n ≤ r ∧ works a r)
  intro thresholds _
  obtain ⟨a, ha, good⟩ := h (thresholds.foldr max 0)
  exact ⟨a, ha, fun _ hx => ⟨_, le_max hx, good⟩⟩

def HaltOn (v : Machine) (p : Bound) (r : Nat) : Prop :=
  ∀ x ∈ Prefix.words r, ∀ w ∈ Prefix.words r,
    (v.eval x w (p.atSize (x.length + w.length))).isSome = true

def Project (v : Machine) (p b : Bound) (x : Bits) : Prop :=
  ∃ w ∈ Prefix.words (b.atSize x.length),
    v.eval x w (p.atSize (x.length + w.length)) = some true

/-- Incluye tanto las pruebas de parada como todos los certificados de
    todas las palabras usadas para refutar a los decisores. -/
def horizon (b : Bound) (r t : Nat) := max r (max t (b.atSize t))

def Works (v : Machine) (p b : Bound) (r t : Nat) : Prop :=
  HaltOn v p (horizon b r t) ∧ ∀ m ∈ Control.pool r, ∃ x ∈ Prefix.words t, r < x.length ∧
    ¬ CorrectAt m (budget r) (Project v p b) x

/-- Todos los cuantificadores en esta prueba local están acotados por listas. -/
def Trial (s : Nat) (p b : Bound) (r t : Nat) : Prop :=
  ∃ v ∈ Control.pool s, Works v p b r t

instance (v : Machine) (p : Bound) (r : Nat) : Decidable (HaltOn v p r) := by
  unfold HaltOn
  infer_instance

instance (v : Machine) (p b : Bound) (x : Bits) : Decidable (Project v p b x) := by
  unfold Project
  infer_instance

instance (v : Machine) (p b : Bound) (r t : Nat) : Decidable (Works v p b r t) := by
  unfold Works CorrectAt
  infer_instance

instance (s : Nat) (p b : Bound) (r t : Nat) : Decidable (Trial s p b r t) := by
  unfold Trial
  infer_instance

theorem project_spec (v : Machine) (p b : Bound) (x : Bits) :
    Project v p b x ↔ ∃ w : Bits, w.length ≤ b.atSize x.length ∧
      v.eval x w (p.atSize (x.length + w.length)) = some true := by
  simp only [Project, Prefix.mem_words]

theorem halts_iff (v : Machine) (p : Bound) :
    Total v p ↔ ∀ r, HaltOn v p r := by
  constructor
  · intro h r x _ w _
    obtain ⟨b, hb⟩ := h x w
    rw [hb]; rfl
  · intro h x w
    have hx := h (max x.length w.length) x ((Prefix.mem_words _ _).mpr (Nat.le_max_left _ _))
      w ((Prefix.mem_words _ _).mpr (Nat.le_max_right _ _))
    exact Option.isSome_iff_exists.mp hx

theorem Works.all_tested_halt {v : Machine} {p b : Bound} {r t : Nat}
    (h : Works v p b r t) {x w : Bits} (hx : x.length ≤ t)
    (hw : w.length ≤ b.atSize x.length) :
    ∃ a, v.eval x w (p.atSize (x.length+w.length)) = some a := by
  have le := b.mono hx
  apply Option.isSome_iff_exists.mp
  exact h.1 x ((Prefix.mem_words _ _).mpr (by unfold horizon; omega))
    w ((Prefix.mem_words _ _).mpr (by unfold horizon; omega))

theorem Works.refutes {v m : Machine} {p b : Bound} {r t : Nat}
    (h : Works v p b r t) (hm : m.q ≤ r) {d : Bound} (hc : d.c ≤ r) (hk : d.k ≤ r)
    {n : Nat} (hn : n ≤ r) : ¬ TailDecides m d (Project v p b) n := by
  intro tail
  obtain ⟨x, _, long, bad⟩ := h.2 m ((Control.mem_pool r _).mpr hm)
  exact bad ((tail x (Nat.lt_of_le_of_lt hn long)).weaken (dominated d hc hk _))

theorem cofinal_separates (v : Machine) (p b : Bound)
    (hi : ∀ n, ∃ r, n ≤ r ∧ ∃ t, Works v p b r t) :
    Verifies v p b (Project v p b) ∧ ¬ InP (Project v p b) := by
  constructor
  · refine ⟨?_, project_spec v p b⟩
    apply (halts_iff _ _).mpr
    intro n x hx w hw
    obtain ⟨r, le, t, h⟩ := hi n
    have grow (y : Bits) (hy : y ∈ Prefix.words n) :
        y ∈ Prefix.words (horizon b r t) :=
      (Prefix.mem_words _ _).mpr (Nat.le_trans ((Prefix.mem_words _ _).mp hy)
        (Nat.le_trans le (Nat.le_max_left _ _)))
    exact h.1 x (grow x hx) w (grow w hw)
  · rintro ⟨m, d, dec⟩
    obtain ⟨r, le, t, h⟩ := hi (m.q + d.c + d.k)
    exact h.refutes (m := m) (d := d) (n := 0) (by omega)
      (by omega) (by omega) (Nat.zero_le _) (fun x _ => dec x)

theorem works_of_defeats {v : Machine} {p b : Bound} {L : Language}
    (ok : Verifies v p b L) {r : Nat} (badLevel : Defeats L r) :
    ∃ t, Works v p b r t := by
  obtain ⟨xs, _, long, bad⟩ := badLevel r
  have eq : L = Project v p b :=
    funext fun x => propext ((ok.2 x).trans (project_spec v p b x).symm)
  refine ⟨maxLength xs,
    (halts_iff v p).mp ok.1 _, ?_⟩
  intro m hm
  obtain ⟨x,hx,h⟩ := bad m ((Control.mem_pool _ _).mp hm)
  exact ⟨x, (Prefix.mem_words _ _).mpr (length_le_maxLength hx), long _ hx, eq ▸ h⟩

theorem trial_of_defeats {v : Machine} {p b : Bound} {L : Language}
    (ok : Verifies v p b L) {r : Nat} (badLevel : Defeats L r) :
    ∃ t, Trial v.q p b r t := by
  obtain ⟨t,good⟩ := works_of_defeats ok badLevel
  exact ⟨t, v, (Control.mem_pool _ _).mpr (Nat.le_refl _), good⟩

theorem trial_of_separation {v : Machine} {p b : Bound} {L : Language}
    (ok : Verifies v p b L) (no : ¬ InP L) (r : Nat) :
    ∃ t, Trial v.q p b r t :=
  trial_of_defeats ok ((outside_iff_defeats _).mp no r)

/-- La uniformidad se concentra en las tres cotas externas. Dentro de
    cada prueba finita se puede variar la tabla completa del verificador. -/
theorem separation_iff_trials :
    ¬ PEqualsNP ↔ ∃ (s : Nat) (p b : Bound), ∀ r, ∃ t, Trial s p b r t := by
  constructor
  · intro h
    obtain ⟨L, ⟨b,v,p,ok⟩, hard⟩ := separation_iff_long_tests.mp h
    exact ⟨v.q,p,b,trial_of_separation ok ((outside_iff_defeats L).mpr hard)⟩
  · rintro ⟨s,p,b,h⟩ eq
    obtain ⟨v,_,hi⟩ := cofinal (Control.pool s) (fun v r => ∃ t, Works v p b r t)
      fun r => by
        obtain ⟨t,v,hv,good⟩ := h r
        exact ⟨v,hv,t,good⟩
    obtain ⟨ok,no⟩ := cofinal_separates v p b hi
    exact no ((eq _).mpr ⟨b,v,p,ok⟩)

end PvsNP.Criterion
