import PvsNP.VariableTime

/-!
Finite-window stabilization for the bounded verifier criterion. The compact
pool contains complete machine tables, not arbitrary languages. Thus a
cofinal family of finite observations can force a *single* total verifier,
whereas one successful finite trial cannot certify totality.
-/
set_option autoImplicit false
namespace PvsNP.Criterion

theorem haltOn_down {v : Machine} {p : Bound} {n N : Nat}
    (h : HaltOn v p N) (le : n ≤ N) : HaltOn v p n := by
  intro x hx w hw
  exact h x ((Prefix.mem_words _ _).mpr (Nat.le_trans ((Prefix.mem_words _ _).mp hx) le))
    w ((Prefix.mem_words _ _).mpr (Nat.le_trans ((Prefix.mem_words _ _).mp hw) le))

/-- Increasing the level raises the state, time and minimum-length demands.
    No monotonicity in the testing horizon is assumed here. -/
theorem works_down {v : Machine} {p b : Bound} {r R t : Nat}
    (h : Works v p b R t) (le : r ≤ R) : Works v p b r t := by
  refine ⟨haltOn_down h.1 (by unfold horizon; omega), ?_⟩
  intro m hm
  obtain ⟨x, hx, long, no⟩ := h.2 m ((Control.mem_pool R m).mpr
    (Nat.le_trans ((Control.mem_pool r m).mp hm) le))
  refine ⟨x,hx,Nat.lt_of_le_of_lt le long,?_⟩
  intro yes
  exact no (yes.weaken (dominated (budget r) (by exact le) (by exact le) _))

theorem trial_down {s r R t : Nat} {p b : Bound}
    (h : Trial s p b R t) (le : r ≤ R) : Trial s p b r t := by
  obtain ⟨v,hv,works⟩ := h
  exact ⟨v,hv,works_down works le⟩

/-- Once the verifier is globally total, extending a successful finite
    horizon cannot invalidate its witnesses. -/
theorem works_up_of_total {v : Machine} {p b : Bound} {r t T : Nat}
    (total : Total v p) (h : Works v p b r t) (le : t ≤ T) :
    Works v p b r T := by
  refine ⟨(halts_iff v p).mp total _,?_⟩
  intro m hm
  obtain ⟨x,hx,long,no⟩ := h.2 m hm
  exact ⟨x,(Prefix.mem_words _ _).mpr (Nat.le_trans ((Prefix.mem_words _ _).mp hx) le),long,no⟩

/-- For fixed states and clock, every non-total verifier has a finite
    failed halting test. There are finitely many tables, so one horizon
    eliminates all of them simultaneously. This is existential, not an
    algorithm computing the horizon from s and p. -/
theorem uniform_halt_horizon (s : Nat) (p : Bound) :
    ∃ H, ∀ v ∈ Control.pool s, ∀ n, H ≤ n →
      (HaltOn v p n ↔ Total v p) := by
  classical
  let good (v : Machine) (H : Nat) :=
    ∀ n, H ≤ n → HaltOn v p n → Total v p
  have mon (v : Machine) (i j : Nat) (le : i ≤ j) (hi : good v i) : good v j :=
    fun n hj => hi n (Nat.le_trans le hj)
  have each (v : Machine) : ∃ H, good v H := by
    by_cases total : Total v p
    · exact ⟨0,fun _ _ _ => total⟩
    · have no : ¬ ∀ n, HaltOn v p n := fun h => total ((halts_iff v p).mpr h)
      obtain ⟨n,hn⟩ := Classical.not_forall.mp no
      exact ⟨n,fun m le h => False.elim (hn (haltOn_down h le))⟩
  obtain ⟨H,h⟩ := finite_time (Control.pool s) good mon each
  exact ⟨H,fun v hv n le => ⟨h v hv n le,fun total => (halts_iff v p).mp total n⟩⟩

/-- At a large enough row or column, every successful finite trial uses
    a globally total verifier. From that point it survives every extension
    of its test horizon, no matter the certificate bound or decider level. -/
theorem trial_eventually_monotone (s : Nat) (p : Bound) :
    ∃ H, ∀ (b : Bound) (r t T : Nat), H ≤ max r t → t ≤ T →
      Trial s p b r t → Trial s p b r T := by
  obtain ⟨H,halting⟩ := uniform_halt_horizon s p
  refine ⟨H,fun b r t T far le h => ?_⟩
  obtain ⟨v,hv,works⟩ := h
  have hg : H ≤ horizon b r t := by unfold horizon; omega
  have total := (halting v hv _ hg).mp works.1
  exact ⟨v,hv,works_up_of_total total works le⟩

/-- An exact semantic classification of one bounded decider level. -/
def GlobalLevel (s : Nat) (p b : Bound) (r : Nat) : Prop :=
  ∃ v ∈ Control.pool s, Total v p ∧
    ∀ m ∈ Control.pool r, ∃ x : Bits, r < x.length ∧
      ¬ CorrectAt m (budget r) (Project v p b) x

theorem globalLevel_of_cofinal {s r : Nat} {p b : Bound}
    (h : ∀ n, ∃ t, n ≤ t ∧ Trial s p b r t) :
    GlobalLevel s p b r := by
  let ok (v : Machine) (n : Nat) := ∃ t, n ≤ t ∧ Works v p b r t
  have each (n : Nat) : ∃ v ∈ Control.pool s, ok v n := by
    obtain ⟨t,le,v,hv,hwork⟩ := h n
    exact ⟨v,hv,t,le,hwork⟩
  obtain ⟨v,hv,hi⟩ := cofinal (Control.pool s) ok each
  refine ⟨v,hv,(halts_iff v p).mpr ?_,?_⟩
  · intro n
    obtain ⟨k,le,t,kt,work⟩ := hi n
    exact haltOn_down work.1 (by unfold horizon; omega)
  · intro m hm
    obtain ⟨k,_,t,_,work⟩ := hi 0
    obtain ⟨x,_,long,no⟩ := work.2 m hm
    exact ⟨x,long,no⟩

theorem eventually_trial_of_globalLevel {s r : Nat} {p b : Bound}
    (h : GlobalLevel s p b r) :
    ∃ T, ∀ t, T ≤ t → Trial s p b r t := by
  obtain ⟨v,hv,total,bad⟩ := h
  let Word := {x : Bits // r < x.length}
  have fail : ∀ m ∈ Control.pool r, ∃ x : Word,
      ¬ CorrectAt m (budget r) (Project v p b) x.val := by
    intro m hm
    obtain ⟨x,long,no⟩ := bad m hm
    exact ⟨⟨x,long⟩,no⟩
  obtain ⟨xs,_,miss⟩ := finite_obstruction (Control.pool r)
    (fun m (x : Word) => CorrectAt m (budget r) (Project v p b) x.val) fail
  let T := maxLength (xs.map Subtype.val)
  have first : Works v p b r T := by
    refine ⟨(halts_iff v p).mp total _,?_⟩
    intro m hm
    obtain ⟨x,hx,no⟩ := miss m hm
    have len : x.val.length ≤ T := length_le_maxLength (List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact ⟨x.val,(Prefix.mem_words _ _).mpr len,x.property,no⟩
  exact ⟨T,fun t le => ⟨v,hv,works_up_of_total total first le⟩⟩

theorem globalLevel_iff_cofinal (s : Nat) (p b : Bound) (r : Nat) :
    GlobalLevel s p b r ↔ ∀ n, ∃ t, n ≤ t ∧ Trial s p b r t := by
  constructor
  · intro h n
    obtain ⟨T,yes⟩ := eventually_trial_of_globalLevel h
    exact ⟨max n T,Nat.le_max_left _ _,yes _ (Nat.le_max_right _ _)⟩
  · exact globalLevel_of_cofinal

/-- Each fixed row of the (r,t)-trial matrix has an eventually constant
    Boolean value, even if early trials were false positives. -/
theorem row_stabilizes (s : Nat) (p b : Bound) (r : Nat) :
    ∃ T, ∀ t, T ≤ t → (Trial s p b r t ↔ GlobalLevel s p b r) := by
  classical
  by_cases h : GlobalLevel s p b r
  · obtain ⟨T,yes⟩ := eventually_trial_of_globalLevel h
    exact ⟨T,fun t le => ⟨fun _ => h,fun _ => yes t le⟩⟩
  · have no : ¬ ∀ n, ∃ t, n ≤ t ∧ Trial s p b r t :=
      fun cof => h (globalLevel_of_cofinal cof)
    obtain ⟨T,hT⟩ := Classical.not_forall.mp no
    refine ⟨T,fun t le => ?_⟩
    exact ⟨fun yes => False.elim (hT ⟨t,le,yes⟩),fun g => False.elim (h g)⟩

/-- Separation can be witnessed by all sufficiently large finite horizons
    at each level, rather than just by an isolated successful horizon. -/
theorem separation_iff_stable_trials :
    ¬ PEqualsNP ↔ ∃ (s : Nat) (p b : Bound), ∀ r, ∃ T,
      ∀ t, T ≤ t → Trial s p b r t := by
  constructor
  · intro h
    obtain ⟨L,⟨b,v,p,ok⟩,hard⟩ := separation_iff_long_tests.mp h
    refine ⟨v.q,p,b,fun r => ?_⟩
    obtain ⟨T,works⟩ := works_of_defeats ok (hard r)
    exact ⟨T,fun t le => ⟨v,(Control.mem_pool _ _).mpr (Nat.le_refl _),
      works_up_of_total ok.1 works le⟩⟩
  · rintro ⟨s,p,b,h⟩
    apply separation_iff_trials.mpr
    exact ⟨s,p,b,fun r => by obtain ⟨T,yes⟩ := h r; exact ⟨T,yes T (Nat.le_refl T)⟩⟩

/-- Equality is equivalent to every fixed verifier budget eventually having
    an entirely empty range of decider levels (for every test horizon). -/
theorem equality_iff_empty_tail :
    PEqualsNP ↔ ∀ (s : Nat) (p b : Bound), ∃ R, ∀ r ≥ R, ∀ t,
      ¬ Trial s p b r t := by
  constructor
  · intro eq s p b
    have notAll : ¬ ∀ r, ∃ t, Trial s p b r t :=
      fun all => (separation_iff_trials.mpr ⟨s,p,b,all⟩) eq
    obtain ⟨R,no⟩ := Classical.not_forall.mp notAll
    exact ⟨R,fun r le t yes => no ⟨t,trial_down yes le⟩⟩
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨s,p,b,all⟩ := separation_iff_trials.mp no
    obtain ⟨R,empty⟩ := h s p b
    obtain ⟨t,yes⟩ := all R
    exact empty R (Nat.le_refl R) t yes

end PvsNP.Criterion
