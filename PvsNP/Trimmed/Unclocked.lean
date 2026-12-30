import PvsNP.Trimmed.Events

/-!
At each length, a single observation budget suffices for every
eventually rejecting member of a finite family, including when the
machine diverges on other inputs. This budget is used for counting,
never for charging the run. Only machine and boundary vary.
-/
set_option autoImplicit false
namespace PvsNP.Trimmed
open TimeSpace Cumulative CNF

theorem clock_exists (m : Machine) (xs : List Bits) :
    ∃ u, ∀ x ∈ xs, ∀ t, m.eval x [] t = some false → m.eval x [] u = some false := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases rej : ∃ t, m.eval x [] t = some false
    · obtain ⟨v,hv⟩ := rej
      refine ⟨max v u,?_⟩
      intro y hy t ht
      rcases List.mem_cons.mp hy with rfl | hy
      · exact m.run_mono _ _ (Nat.le_max_left ..) _ _ hv
      · exact m.run_mono _ _ (Nat.le_max_right ..) _ _ (hu y hy t ht)
    · refine ⟨u,?_⟩
      intro y hy t ht
      rcases List.mem_cons.mp hy with rfl | hy
      · exact False.elim (rej ⟨t,ht⟩)
      · exact hu y hy t ht

noncomputable def clock (m : Machine) (n k : Nat) :=
  Classical.choose (clock_exists m (testSet k n))

theorem observed {m : Machine} {n k t : Nat} {x : Bits} (hx : x ∈ testSet k n)
    (reject : m.eval x [] t = some false) :
    m.eval x [] (clock m n k) = some false :=
  Classical.choose_spec (clock_exists m (testSet k n)) x hx t reject

def description (s : Scheme) (m : Machine) (x : Bits) (u p : Nat) :=
  record s m x (2*u) u {state := m.start} p

def depth (k : Nat) := 2 * margin k

def ShortAt (s : Scheme) (n k : Nat) (z : Budget) (x : Bits) : Prop :=
  z.store ∈ boundaries k n ∧ AcceptsYes z.machine n ∧
    z.machine.eval x [] (clock z.machine n k) = some false ∧
    (description s z.machine x (clock z.machine n k) z.store).length < depth k

open Classical in
noncomputable def shortWords (s : Scheme) (n k : Nat) (z : Budget) :=
  (testSet k n).filter (fun x => decide (ShortAt s n k z x))

theorem shortWords_spec {s : Scheme} {n k : Nat} {z : Budget} {x : Bits} :
    x ∈ shortWords s n k z ↔ x ∈ testSet k n ∧ ShortAt s n k z x := by
  simp [shortWords]

theorem shortWords_size (s : Scheme) {n k : Nat} (scale : Scale n k) (z : Budget) :
    (shortWords s n k z).length ≤ 2^(depth k) := by
  apply short_count _ ((test_nodup scale).filter _)
    (fun x => description s z.machine x (clock z.machine n k) z.store)
  · intro u hu v hv eq
    obtain ⟨au,hp,yes,ru,_⟩ := shortWords_spec.mp hu
    obtain ⟨av,_,_,rv,_⟩ := shortWords_spec.mp hv
    apply wire_inj scale hp z.machine yes au av ru rv
    unfold description record at eq
    exact congrArg (List.flatMap packet) (s.unique eq)
  · intro u hu
    exact (shortWords_spec.mp hu).2.2.2.2

/-- Use just the zero time slice of the old finite population. -/
def observers (n k : Nat) :=
  (population n k).filter (fun z => z.time == 0)

noncomputable def exceptional (n k : Nat) (s : Scheme) :=
  (observers n k).flatMap (shortWords s n k)

theorem exceptional_size {n k : Nat} (scale : Scale n k) (s : Scheme) :
    (exceptional n k s).length ≤ 2^(3*margin k) := by
  have h := DecisionDiagram.flatMap_count _ (observers n k) _ (fun z _ => shortWords_size s scale z)
  apply Nat.le_trans h
  rw [show 3*margin k = depth k + margin k by unfold depth; omega,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_trans List.filter_sublist.length_le (population_bound scale))

theorem full_record {n k : Nat} (scale : Scale n k) {x : Bits} (hx : x ∈ testSet k n)
    {s : Scheme} (good : x ∉ exceptional n k s)
    {m : Machine} (cap : m.q ≤ stateCap k) (yes : AcceptsYes m n)
    {t : Nat} (reject : m.eval x [] t = some false) (p : Nat) (hp : p ∈ boundaries k n) :
    depth k ≤ (record s m x (2*clock m n k) t {state := m.start} p).length := by
  have run := observed hx reject
  have same := crossings_stable m x ⟨p,0⟩ (2*clock m n k) (rightOf p 0) reject run
  unfold record
  rw [same]
  apply Nat.le_of_not_gt
  intro small
  have lt := (boundary_spec scale hp).2.2.2
  have member : Budget.mk m 0 p ∈ observers n k :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨m,(Control.mem_pool _ _).mpr cap,
      List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨p,List.mem_range.mpr lt,rfl⟩⟩⟩,rfl⟩
  exact good (List.mem_flatMap.mpr ⟨_,member,
    shortWords_spec.mpr ⟨hx,hp,yes,run,small⟩⟩)

/-- Any subset of the middle boundaries can be chosen after the run. -/
theorem local_bound {n k : Nat} (scale : Scale n k) {x : Bits} (hx : x ∈ testSet k n)
    {s : Scheme} (good : x ∉ exceptional n k s)
    {m : Machine} (cap : m.q ≤ stateCap k) (yes : AcceptsYes m n)
    {t : Nat} (reject : m.eval x [] t = some false)
    (ps : List Nat) (sub : ps ⊆ boundaries k n) (nd : ps.Nodup)
    {w : Nat → Nat} (cost : Covers s m x (2*clock m n k) t {state := m.start} w) :
    depth k * ps.length ≤ capped (depth k) w (times m x ps t) := by
  apply Nat.le_trans _ (event_charge s m x _ _ _ ps nd _ _ cost)
  apply sum_lower
  intro p hp
  have := full_record scale hx good cap yes reject p (sub hp)
  omega

end PvsNP.Trimmed
