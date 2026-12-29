import PvsNP.FiniteCriterion

/-!
Si se varía solo el reloj de verificación entre niveles, la compacidad
produce un verificador que siempre termina, sin un tiempo polinómico uniforme.
-/
set_option autoImplicit false
namespace PvsNP.Criterion

def Terminates (v : Machine) : Prop :=
  ∀ x w : Bits, ∃ n a, v.eval x w n = some a

def EventuallyAccepts (v : Machine) (b : Bound) (x : Bits) : Prop :=
  ∃ w : Bits, w.length ≤ b.atSize x.length ∧ ∃ n, v.eval x w n = some true

theorem eval_unique {v : Machine} {x w : Bits} {k l : Nat} {a d : Bool}
    (hk : v.eval x w k = some a) (hl : v.eval x w l = some d) : a = d := by
  have u : v.eval x w (max k l) = some a := v.run_mono x w (Nat.le_max_left _ _) _ _ hk
  have t : v.eval x w (max k l) = some d := v.run_mono x w (Nat.le_max_right _ _) _ _ hl
  exact Option.some.inj (u.symm.trans t)

theorem project_agrees {v : Machine} {p b : Bound} {x : Bits}
    (halts : ∀ w : Bits, w.length ≤ b.atSize x.length →
      ∃ a, v.eval x w (p.atSize (x.length+w.length)) = some a) :
    Project v p b x ↔ EventuallyAccepts v b x := by
  rw [project_spec]
  constructor
  · rintro ⟨w, le, yes⟩
    exact ⟨w, le, _, yes⟩
  · rintro ⟨w, le, _, yes⟩
    obtain ⟨a, ha⟩ := halts w le
    exact ⟨w, le, ha.trans (congrArg some (eval_unique ha yes))⟩

theorem polynomial_clock {v : Machine} {p : Bound} (b : Bound) (h : Total v p) :
    InNP (EventuallyAccepts v b) := by
  refine ⟨b, v, p, h, fun x => ?_⟩
  exact (project_agrees (p := p) fun w _ => h x w).symm.trans (project_spec v p b x)

theorem varying_forward (v : Machine) (b : Bound)
    (hi : ∀ n, ∃ r, n ≤ r ∧ ∃ p t, Works v p b r t) :
    Terminates v ∧ ¬ InP (EventuallyAccepts v b) := by
  constructor
  · intro x w
    obtain ⟨r, le, p, t, h⟩ := hi (max x.length w.length)
    have yes := h.1 x ((Prefix.mem_words _ _).mpr (by unfold horizon; omega))
      w ((Prefix.mem_words _ _).mpr (by unfold horizon; omega))
    exact ⟨_, Option.isSome_iff_exists.mp yes⟩
  · rintro ⟨m, d, ok⟩
    obtain ⟨r, le, p, t, h⟩ := hi (m.q + d.c + d.k)
    obtain ⟨x, hx, _, no⟩ := h.2 m ((Control.mem_pool r m).mpr (by omega))
    have eq : Project v p b x ↔ EventuallyAccepts v b x :=
      project_agrees fun _ hw => h.all_tested_halt ((Prefix.mem_words _ _).mp hx) hw
    obtain ⟨a,ha,yes⟩ := ok x
    exact no (CorrectAt.weaken (m := m) (p := d) ⟨a,ha,eq.trans yes⟩
      (dominated d (r := r) (by omega) (by omega) _))

/-- Para cualquier lista finita de condiciones monótonas, si cada una
    se cumple a algún tiempo, hay un tiempo común. -/
theorem finite_time {α : Type} (xs : List α) (good : α → Nat → Prop)
    (mon : ∀ a i j, i ≤ j → good a i → good a j)
    (event : ∀ a, ∃ n, good a n) :
    ∃ n, ∀ a ∈ xs, good a n := by
  induction xs with
  | nil => exact ⟨0,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨t,ht⟩ := event x
    refine ⟨max t n, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact mon _ _ _ (Nat.le_max_left _ _) ht
    · exact mon _ _ _ (Nat.le_max_right _ _) (h _ ha)

def constantTime (n : Nat) : Bound := ⟨n,0⟩

theorem finite_clock {v : Machine} (h : Terminates v) (l : Nat) :
    ∃ c, HaltOn v (constantTime c) l := by
  let ok := fun (x w : Bits) (n : Nat) => ∃ a, v.eval x w n = some a
  have mon (x w : Bits) (i j : Nat) (le : i ≤ j) : ok x w i → ok x w j := by
    rintro ⟨a,ha⟩; exact ⟨a, v.run_mono x w le _ _ ha⟩
  have each (x : Bits) := finite_time (Prefix.words l) (ok x) (mon x) (h x)
  obtain ⟨c, hc⟩ := finite_time (Prefix.words l)
    (fun x n => ∀ w ∈ Prefix.words l, ok x w n)
    (fun x i j le hi w hw => mon x w i j le (hi w hw)) each
  refine ⟨c, fun x hx w hw => ?_⟩
  obtain ⟨a,ha⟩ := hc x hx w hw
  simp [constantTime, Bound.atSize, ha]

theorem varying_reverse {v : Machine} {b : Bound}
    (h : Terminates v) (no : ¬ InP (EventuallyAccepts v b)) (r : Nat) :
    ∃ c t, Works v (constantTime c) b r t := by
  obtain ⟨xs, _, long, bad⟩ := (outside_iff_defeats _).mp no r r
  let t := maxLength xs
  obtain ⟨c,clock⟩ := finite_clock h (horizon b r t)
  refine ⟨c,t,clock,fun m hm => ?_⟩
  obtain ⟨x,hx,miss⟩ := bad m ((Control.mem_pool _ _).mp hm)
  have len : x.length ≤ t := length_le_maxLength hx
  have eq : Project v (constantTime c) b x ↔ EventuallyAccepts v b x := by
    apply project_agrees
    intro w hw
    have le := b.mono len
    apply Option.isSome_iff_exists.mp
    exact clock x ((Prefix.mem_words _ _).mpr (by unfold horizon; omega))
      w ((Prefix.mem_words _ _).mpr (by unfold horizon; omega))
  refine ⟨x,(Prefix.mem_words _ _).mpr len,long x hx,?_⟩
  rintro ⟨z,hz,iff⟩
  exact miss ⟨z,hz,eq.symm.trans iff⟩

/-- Este cambio de orden de cuantificadores conserva la exclusión de P
    pero cambia la hipótesis sobre el tiempo de verificación. -/
theorem varying_time_iff :
    (∃ (s : Nat) (b : Bound), ∀ r, ∃ p t, Trial s p b r t) ↔
    ∃ (v : Machine) (b : Bound), Terminates v ∧ ¬ InP (EventuallyAccepts v b) := by
  constructor
  · rintro ⟨s,b,h⟩
    obtain ⟨v,_,hi⟩ := cofinal (Control.pool s) (fun v r => ∃ p t, Works v p b r t)
      fun r => by
        obtain ⟨p,t,v,hv,good⟩ := h r
        exact ⟨v,hv,p,t,good⟩
    exact ⟨v,b,varying_forward v b hi⟩
  · rintro ⟨v,b,h,no⟩
    refine ⟨v.q,b,fun r => ?_⟩
    obtain ⟨c,t,good⟩ := varying_reverse h no r
    exact ⟨constantTime c,t,v,(Control.mem_pool _ _).mpr (Nat.le_refl _),good⟩

end PvsNP.Criterion
