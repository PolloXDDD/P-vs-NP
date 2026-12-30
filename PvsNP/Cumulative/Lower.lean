import PvsNP.Cumulative.Intersection

/-!
An integrated storage bound on canonical unsatisfiable inputs. The
schedule can shrink after erasures and can differ from run to run.
The same input also satisfies the earlier peak-space bound.
-/
set_option autoImplicit false
namespace PvsNP.Cumulative
open TimeSpace CNF

theorem sum_lower (ps : List Nat) (w : Nat → Nat) (d : Nat)
    (lo : ∀ p ∈ ps, d ≤ w p) : d*ps.length ≤ (ps.map w).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (lo p (List.mem_cons_self ..))
      (ih (fun _ h => lo _ (List.mem_cons_of_mem _ h)))

def During (m : Machine) (x : Bits) (t : Nat) (r : Nat → Nat) : Prop :=
  ∀ i, i ≤ t → ∀ c, atTime m x i = .live c → Stored (r i) c

def charge (q t : Nat) (r : Nat → Nat) : Nat :=
  (q.log2 + 5)*t + 5*((List.range' 1 t).map r).sum

theorem typical_charge {n k : Nat} (scale : Scale n k) {x : Bits} (hx : x ∈ testSet k n)
    (typical : x ∉ rare n k) (m : Machine) (cap : m.q ≤ stateCap k) (yes : AcceptsYes m n)
    (t : Nat) (r : Nat → Nat) (reject : m.eval x [] t = some false) (sp : During m x t r) :
    n*n ≤ 512 * charge m.q t r * n.log2 := by
  change n*n ≤ 512 * ((m.q.log2+5)*t + 5*((List.range' 1 t).map r).sum) * n.log2
  rw [←bill_formula]
  by_cases soon : t < n*n
  · have low := sum_lower _ (fun p => (wire m x t p).length) _
      (typical_long scale hx typical m cap yes soon reject)
    have nd : (boundaries k n).Nodup := List.nodup_range' 1
    have upper := total_charge m x (2*t) t {state := m.start} _ nd r sp
    have total := Nat.le_trans low upper
    rw [boundaries,List.length_range'] at total
    have sq := scale.square
    rw [←margin_eq scale.large] at sq
    have step : 256*(4*margin k*middle k n) ≤ 512 * bill m.q t r := by
      rw [show 4*margin k = 2*(2*margin k) by omega,Nat.mul_assoc 2 (2*margin k)]
      omega
    exact Nat.le_trans sq (Nat.mul_le_mul_right _ step)
  · have tm := bill_time m.q t r
    have log := Nat.mul_le_mul_left (512 * bill m.q t r) scale.log_pos
    omega

/-- One common set, excluding both kinds of exceptional word.
    A word can occur repeatedly in these lists, so this bounds
    the number of distinct exceptions as well. -/
noncomputable def excluded (n k : Nat) :=
  rare n k ++ (population n k).flatMap (exceptions n k)

theorem excluded_size {n k : Nat} (scale : Scale n k) :
    (excluded n k).length ≤ 2^(3*margin k+1) := by
  have u := union_bound scale
  rw [test_size,←margin_eq scale.large,show 4*margin k = 3*margin k + margin k by omega,
    Nat.pow_add] at u
  have b := Nat.le_of_mul_le_mul_right u (Nat.two_pow_pos _)
  have a := rare_bound scale
  rw [excluded,List.length_append,Nat.pow_succ]
  omega

theorem together {n k : Nat} (scale : Scale n k) :
    ∃ x ∈ testSet k n, x ∉ rare n k ∧ Resists n k x := by
  apply Classical.byContradiction
  intro no
  have sub : testSet k n ⊆ excluded n k := by
    intro x hx
    by_cases bad : x ∈ rare n k
    · exact List.mem_append_left _ bad
    · exact List.mem_append_right _ (exception_cover scale hx (fun r => no ⟨x,hx,bad,r⟩))
  have b := Nat.le_trans (List.Nodup.length_le_of_subset (test_nodup scale) sub)
    (excluded_size scale)
  rw [test_size,←margin_eq scale.large] at b
  have m := Nat.mul_le_mul scale.large (cap_low scale.large)
  have h : 3*margin k + 1 < 4*margin k := by unfold margin; omega
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) h) b

/-- Choose a sequence common to both tradeoffs. This is an
    existence theorem. No efficient selection is assumed. -/
theorem select {n : Nat} (big : threshold ≤ n) :
    ∃ f : Formula, (formulaCode f).length = n ∧ ¬ Satisfiable f ∧
      ∀ m : Machine, (24576*m.q*n.log2^2 ≤ n ∨ outset m.q ≤ n) → AcceptsYes m n →
        ∀ t, m.eval (formulaCode f) [] t = some false →
          (∀ s, Span m (formulaCode f) t s →
            n*n ≤ 512 * (t * message m.q s) * n.log2) ∧
          (∀ r, During m (formulaCode f) t r →
            n*n ≤ 512 * charge m.q t r * n.log2) := by
  obtain ⟨k,scale⟩ := choose_scale n big
  obtain ⟨x,hx,typ,hard⟩ := together scale
  obtain ⟨len,f,rfl,unsat⟩ := test_unsat scale hx
  refine ⟨f,len,unsat,?_⟩
  intro m ok yes t reject
  have cap := ok.elim scale.control_range scale.fixed_control
  exact ⟨fun s sp => hard m cap yes t s ⟨sp.storage,reject⟩,
    fun r sp => typical_charge scale hx typ m cap yes t r reject sp⟩

noncomputable def word (n : Nat) : Formula :=
  if big : threshold ≤ n then Classical.choose (select big) else []

theorem eventually_integrated (m : Machine) (p : Bound) (dec : Decides m p LanguageOfCNF)
    {n : Nat} (late : outset m.q ≤ n) :
    (formulaCode (word n)).length = n ∧ ¬ Satisfiable (word n) ∧
    ∀ t r, (∃ b, m.eval (formulaCode (word n)) [] t = some b) →
      During m (formulaCode (word n)) t r →
      n*n ≤ 512 * ((m.q.log2 + 5)*t + 5*((List.range' 1 t).map r).sum) * n.log2 := by
  have big := Nat.le_trans (threshold_le _) late
  have spec := Classical.choose_spec (select big)
  have e : word n = Classical.choose (select big) := by rw [word,dite_eq_left big]
  rw [←e] at spec
  obtain ⟨len,no,h⟩ := spec
  refine ⟨len,no,?_⟩
  rintro t r ⟨b,run⟩ sp
  obtain ⟨v,ref,ok⟩ := dec (formulaCode (word n))
  have eq := unique_answer run ref
  have ne : b ≠ true := fun ht => no ((language_iff_sat _).mp (ok.mpr (eq.symm.trans ht)))
  have reject : m.eval (formulaCode (word n)) [] t = some false := by
    cases b with
    | false => exact run
    | true => contradiction
  exact (h m (.inr late) (decider_yes dec n) t reject).2 r sp

end PvsNP.Cumulative
