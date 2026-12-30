import PvsNP.TimeSpace.Population

/-!
One and the same word defeats every cheap rejection by a growing
population of controls accepting the yes side. The proof counts the
union of the exceptional sets, preserving the order of quantifiers.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF

def Resists (n k : Nat) (x : Bits) : Prop :=
  ∀ m : Machine, m.q ≤ stateCap k → AcceptsYes m n →
    ∀ T s, Within m T s x → n*n ≤ 512 * (T * message m.q s) * n.log2

def Exception (n : Nat) (z : Budget) (x : Bits) : Prop :=
  AcceptsYes z.machine n ∧
    512 * (z.time * message z.machine.q z.store) * n.log2 < n*n ∧
    Within z.machine z.time z.store x

open Classical in
noncomputable def exceptions (n k : Nat) (z : Budget) : List Bits :=
  (testSet k n).filter (fun x => decide (Exception n z x))

theorem exception_bound {n k : Nat} (scale : Scale n k) (z : Budget) :
    (exceptions n k z).length * 2^(2*margin k) ≤ (testSet k n).length := by
  classical
  by_cases h : ∃ x, Exception n z x
  · obtain ⟨_,yes,small,_⟩ := h
    exact deficit scale z.machine yes (two_margins_lost scale z.machine small)
      _ (fun _ _ hit => (of_decide_eq_true hit : Exception n z _).2.2)
  · have empty : exceptions n k z = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      exact h ⟨x,of_decide_eq_true (List.mem_filter.mp hx).2⟩
    simp [empty]

theorem exception_cover {n k : Nat} (scale : Scale n k) {x : Bits} (hx : x ∈ testSet k n)
    (bad : ¬ Resists n k x) :
    x ∈ (population n k).flatMap (exceptions n k) := by
  classical
  apply Classical.byContradiction
  intro absent
  apply bad
  intro m cap yes t s cheap
  apply Nat.le_of_not_gt
  intro small
  have pos : 0 < t := by
    cases t with
    | zero => exact False.elim (by have h := cheap.2; simp [Machine.eval,Machine.run] at h)
    | succ => omega
  exact absent (List.mem_flatMap.mpr ⟨_,in_population scale m cap pos small,
    List.mem_filter.mpr ⟨hx,decide_eq_true (show Exception n ⟨m,t,s⟩ x from ⟨yes,small,cheap⟩)⟩⟩)

theorem scaled_sum {A B : Type} (as : List A) (f : A → List B) {r L : Nat}
    (h : ∀ a, (f a).length * r ≤ L) :
    (as.flatMap f).length * r ≤ as.length * L := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

/-- Even counted with multiplicities, exceptions for all budgets
    and all controls occupy at most a 2^(-b/4) share of the family. -/
theorem union_bound {n k : Nat} (scale : Scale n k) :
    ((population n k).flatMap (exceptions n k)).length * 2^(margin k) ≤
      (testSet k n).length := by
  have h := scaled_sum (population n k) (exceptions n k) (exception_bound scale)
  have total := Nat.le_trans h (Nat.mul_le_mul_right _ (population_bound scale))
  rw [Nat.two_mul,Nat.pow_add,←Nat.mul_assoc,Nat.mul_comm (2^margin k)] at total
  exact Nat.le_of_mul_le_mul_right total (Nat.two_pow_pos _)

/-- Quantitative simultaneous form. The good subfamily is fixed
    before choosing a machine or its claimed budgets. -/
theorem common_family {n k : Nat} (scale : Scale n k) :
    ∃ good : List Bits, good ⊆ testSet k n ∧ good.Nodup ∧
      ((testSet k n).length - good.length) * 2^(margin k) ≤ (testSet k n).length ∧
      ∀ x ∈ good, Resists n k x := by
  classical
  let p := fun x => decide (Resists n k x)
  let good := (testSet k n).filter p
  let bad := (testSet k n).filter (fun x => !(p x))
  have nd := test_nodup scale
  refine ⟨good,List.filter_sublist.subset,nd.filter p,?_,?_⟩
  · have sub : bad ⊆ (population n k).flatMap (exceptions n k) := by
      intro x hx
      obtain ⟨mem,h⟩ := List.mem_filter.mp hx
      exact exception_cover scale mem (by simpa [p] using h)
    have len : (testSet k n).length - good.length = bad.length := by
      have e : good.length + bad.length = (testSet k n).length :=
        DecisionDiagram.partition_length p _
      omega
    rw [len]
    have card := List.Nodup.length_le_of_subset (nd.filter _) sub
    exact Nat.le_trans (Nat.mul_le_mul_right _ card) (union_bound scale)
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem common_word {n k : Nat} (scale : Scale n k) :
    ∃ x ∈ testSet k n, Resists n k x := by
  obtain ⟨good,sub,_,bound,h⟩ := common_family scale
  have pos : 0 < (testSet k n).length := by rw [test_size]; exact Nat.two_pow_pos _
  have enough : 2 ≤ 2^margin k := by
    have hk := scale.large
    have p := Nat.mul_pos (show 0 < k by omega) (show 0 < stateCap k by
      have := cap_low hk
      omega)
    exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by unfold margin; omega)
  cases good with
  | nil =>
    simp only [List.length_nil,Nat.sub_zero] at bound
    exact False.elim (by
      have := Nat.le_trans (Nat.mul_le_mul_left _ enough) bound
      omega)
  | cons x xs => exact ⟨x,sub (List.mem_cons_self ..),h x (List.mem_cons_self ..)⟩

/-- One canonical unsatisfiable formula per length, chosen before
    any machine. This also quantifies over every rejecting time and
    every valid work-span bound for that very same run. -/
theorem simultaneous (n : Nat) (large : threshold ≤ n) :
    ∃ k, Scale n k ∧ ∃ f : Formula, (formulaCode f).length = n ∧ ¬ Satisfiable f ∧
      ∀ m : Machine, m.q ≤ stateCap k → AcceptsYes m n → ∀ T s,
        m.eval (formulaCode f) [] T = some false → Span m (formulaCode f) T s →
          n*n ≤ 512 * (T * (m.q.log2 + 4*s + 4)) * n.log2 := by
  obtain ⟨k,scale⟩ := choose_scale n large
  obtain ⟨x,hx,hard⟩ := common_word scale
  obtain ⟨len,f,rfl,no⟩ := test_unsat scale hx
  exact ⟨k,scale,f,len,no,fun m cap yes t s reject sp =>
    hard m cap yes t s ⟨sp.storage,reject⟩⟩

end PvsNP.TimeSpace
