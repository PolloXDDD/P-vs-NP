import PvsNP.TimeSpace.Lower
import PvsNP.GreedyCut

/-!
A distributional strengthening on canonical unsatisfiable words.
The family is independent of the machine. Below the tradeoff bound
at least half its members escape the combined budgets.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF CNFBound

noncomputable def diagonal (k n : Nat) (xs : Table) : Bits :=
  formulaCode (instanceCNF k n xs xs)

noncomputable def testSet (k n : Nat) := (family k).map (diagonal k n)

theorem test_size (k n : Nat) : (testSet k n).length = 2^(payload k) := by
  rw [testSet,List.length_map,family,table_count]
  rfl

theorem distinct_diagonal {k n : Nat} (scale : Scale n k) {xs ys : Table}
    (hx : xs ∈ family k) (hy : ys ∈ family k)
    (eq : diagonal k n xs = diagonal k n ys) : xs = ys := by
  unfold diagonal at eq
  rw [instance_code,instance_code] at eq
  have same := List.append_inj_left eq (by
    rw [List.length_append,List.length_append,side_length scale.large _ hx,
      side_length scale.large _ hy])
  have mix : formulaCode (instanceCNF k n xs ys) = diagonal k n ys := by
    rw [diagonal,instance_code,instance_code,same]
  apply Classical.byContradiction
  intro ne
  have yes := (instance_correct n hx hy).mpr ne
  rw [mix] at yes
  exact (instance_correct n hy hy).mp yes rfl

theorem test_nodup {k n : Nat} (scale : Scale n k) : (testSet k n).Nodup :=
  Lookup.map_unique (table_unique ..) (fun _ hx _ hy => distinct_diagonal scale hx hy)

theorem test_unsat {k n : Nat} (scale : Scale n k) {x : Bits} (hx : x ∈ testSet k n) :
    x.length = n ∧ ∃ f : Formula, x = formulaCode f ∧ ¬ Satisfiable f := by
  obtain ⟨xs,h,rfl⟩ := List.mem_map.mp hx
  exact ⟨instance_length scale h h,_,rfl,fun sat => (instance_sat n h h).mp sat rfl⟩

def Within (m : Machine) (T s : Nat) (x : Bits) : Prop :=
  Storage m x T s ∧ m.eval x [] T = some false

/-- A deficit of d transcript bits leaves at most a fraction 2^(-d)
    of the diagonal family rejectable within both budgets. -/
theorem deficit {n k T s d : Nat} (scale : Scale n k) (m : Machine)
    (yes : AcceptsYes m n)
    (loss : message m.q s * (T / middle k n) + d ≤ payload k)
    (p : Bits → Bool) (sound : ∀ x ∈ testSet k n, p x = true → Within m T s x) :
    ((testSet k n).filter p).length * 2^d ≤ (testSet k n).length := by
  let ids := (family k).filter (fun xs => p (diagonal k n xs))
  have easy (xs : Table) (h : xs ∈ ids) : CheapNo m T s (instanceCNF k n xs xs) := by
    obtain ⟨hx,ok⟩ := List.mem_filter.mp h
    exact sound _ (List.mem_map.mpr ⟨xs,hx,rfl⟩) ok
  have nd : ids.Nodup := (table_unique ..).filter _
  have b := subset_bound scale m yes ids nd (fun _ h => (List.mem_filter.mp h).1) easy
  have c := Nat.le_trans b (Nat.pow_le_pow_left (choices_bound m.q s) _)
  rw [←Nat.pow_mul] at c
  rw [test_size,testSet,List.filter_map,List.length_map]
  exact Nat.le_trans (Nat.mul_le_mul_right (2^d) c) (by
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) loss)

theorem one_bit_lost {n k T s : Nat} (scale : Scale n k) (m : Machine)
    (small : 256 * (T * message m.q s) * n.log2 < n*n) :
    message m.q s * (T / middle k n) + 1 ≤ payload k := by
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_not_ge
  intro h
  have t : payload k * middle k n ≤ T * message m.q s := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
    rw [Nat.mul_assoc,Nat.mul_comm (message m.q s)]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self T _)
  exact Nat.not_le_of_lt small (Nat.le_trans scale.square
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t)))

/-- The same family works for all machines and budgets at length n.
    The subset of hard inputs can depend on the machine. -/
theorem many_hard (n : Nat) (large : threshold ≤ n) :
    ∃ k, Scale n k ∧ (testSet k n).Nodup ∧ (testSet k n).length = 2^(payload k) ∧
      n ≤ 192 * payload k * n.log2 ∧
      (∀ x ∈ testSet k n, x.length = n ∧ ∃ f, x = formulaCode f ∧ ¬ Satisfiable f) ∧
      ∀ m T s, AcceptsYes m n → 256 * (T * message m.q s) * n.log2 < n*n →
        ∃ hard : List Bits, hard ⊆ testSet k n ∧ hard.Nodup ∧
          (testSet k n).length ≤ 2*hard.length ∧ ∀ x ∈ hard, ¬ Within m T s x := by
  classical
  obtain ⟨k,scale⟩ := choose_scale n large
  obtain ⟨log,upper,_⟩ := scale.bounds
  have size : n ≤ 192 * payload k * n.log2 := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans upper (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ log))
  refine ⟨k,scale,test_nodup scale,test_size _ _,size,fun _ h => test_unsat scale h,?_⟩
  intro m T s yes small
  let p := fun x => decide (Within m T s x)
  have loss := one_bit_lost scale m small
  have few := deficit scale m yes loss p (fun _ _ h => of_decide_eq_true h)
  have parts := DecisionDiagram.partition_length p (testSet k n)
  refine ⟨_,List.filter_sublist.subset,(test_nodup scale).filter (fun x => !(p x)),?_,?_⟩
  · rw [Nat.pow_one] at few
    omega
  · intro x hx
    simpa [p] using (List.mem_filter.mp hx).2

end PvsNP.TimeSpace
