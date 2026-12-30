import PvsNP.Trimmed.Unclocked

/-!
A large simultaneous family for any finite menu of packet schemes.
The peak-space inequality from TimeSpace is preserved. A choice of
word is made before machine, time, boundaries, storage and deletions.
-/
set_option autoImplicit false
namespace PvsNP.Trimmed
open TimeSpace Cumulative CNF

structure Good (ss : List Scheme) (n k : Nat) (x : Bits) : Prop where
  member : x ∈ testSet k n
  peak : Resists n k x
  long : ∀ s ∈ ss, x ∉ exceptional n k s

noncomputable def badWords (ss : List Scheme) (n k : Nat) :=
  ss.flatMap (exceptional n k) ++ (population n k).flatMap (exceptions n k)

theorem badWords_size (ss : List Scheme) {n k : Nat} (scale : Scale n k) :
    (badWords ss n k).length ≤ 2^(3*margin k) * (ss.length+1) := by
  have u := union_bound scale
  rw [test_size,←margin_eq scale.large,show 4*margin k = 3*margin k + margin k by omega,
    Nat.pow_add] at u
  rw [badWords,List.length_append,Nat.mul_succ]
  exact Nat.add_le_add (DecisionDiagram.flatMap_count _ ss _ (fun s _ => exceptional_size scale s))
    (Nat.le_of_mul_le_mul_right u (Nat.two_pow_pos _))

/-- At most (|ss|+1) / 2^(b/4) of the diagonal family is lost. -/
theorem many (ss : List Scheme) {n k : Nat} (scale : Scale n k) :
    ∃ xs : List Bits, xs ⊆ testSet k n ∧ xs.Nodup ∧
      (testSet k n).length - xs.length ≤ 2^(3*margin k) * (ss.length+1) ∧
      ∀ x ∈ xs, Good ss n k x := by
  classical
  let keep := fun x => decide (x ∉ badWords ss n k)
  let xs := (testSet k n).filter keep
  let ys := (testSet k n).filter fun x => !(keep x)
  have nd := test_nodup scale
  refine ⟨xs,List.filter_sublist.subset,nd.filter _,?_,?_⟩
  · have sub : ys ⊆ badWords ss n k := by
      intro x hx
      simpa [keep] using (List.mem_filter.mp hx).2
    have split : xs.length + ys.length = (testSet k n).length :=
      DecisionDiagram.partition_length keep _
    have bound := Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter _) sub)
      (badWords_size ss scale)
    rw [←split,Nat.add_sub_cancel_left]
    exact bound
  · intro x hx
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hx
    have single : x ∉ badWords ss n k := of_decide_eq_true ok
    refine ⟨mem,Classical.byContradiction (fun no =>
      single (List.mem_append_right _ (exception_cover scale mem no))),?_⟩
    intro s hs e
    exact single (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,hs,e⟩))

theorem pick {ss : List Scheme} {n k : Nat} (scale : Scale n k)
    (room : ss.length+1 < 2^margin k) :
    ∃ x, Good ss n k x := by
  obtain ⟨xs,_,_,lost,good⟩ := many ss scale
  cases xs with
  | nil =>
    rw [test_size,←margin_eq scale.large,show 4*margin k = 3*margin k + margin k by omega,
      Nat.pow_add,List.length_nil,Nat.sub_zero] at lost
    exact False.elim (Nat.not_le_of_lt room (Nat.le_of_mul_le_mul_left lost (Nat.two_pow_pos _)))
  | cons x xs => exact ⟨x,good x (List.mem_cons_self ..)⟩

/-- The scale and the formula are selected together. -/
structure Sample (ss : List Scheme) (n : Nat) where
  k : Nat
  scale : Scale n k
  formula : Formula
  length : (formulaCode formula).length = n
  no : ¬ Satisfiable formula
  good : Good ss n k (formulaCode formula)

theorem sample_exists {ss : List Scheme} {n : Nat} (large : threshold ≤ n)
    (room : ∀ k, Scale n k → ss.length+1 < 2^margin k) : Nonempty (Sample ss n) := by
  obtain ⟨k,scale⟩ := choose_scale n large
  obtain ⟨x,hx⟩ := pick scale (room k scale)
  obtain ⟨len,f,rfl,no⟩ := test_unsat scale hx.member
  exact ⟨⟨k,scale,f,len,no,hx⟩⟩

theorem menu_room {ss : List Scheme} {n k : Nat} (scale : Scale n k)
    (few : ss.length ≤ 6) : ss.length + 1 < 2^margin k := by
  have enough := Nat.mul_le_mul scale.large (cap_low scale.large)
  have h : 8 ≤ 2^margin k := Nat.pow_le_pow_right (n := 2) (i := 3)
    (by decide) (by unfold margin; omega)
  omega

def Eligible (m : Machine) (n : Nat) : Prop :=
  24576*m.q*n.log2^2 ≤ n ∨ outset m.q ≤ n

namespace Sample
variable {ss : List Scheme} {n : Nat} (a : Sample ss n)

def input := formulaCode a.formula
def visits (m : Machine) (t : Nat) := times m a.input (boundaries a.k n) t

theorem control {m : Machine} (ok : Eligible m n) : m.q ≤ stateCap a.k :=
  ok.elim a.scale.control_range a.scale.fixed_control

theorem peak {m : Machine} (ok : Eligible m n) (yes : AcceptsYes m n)
    {t s : Nat} (reject : m.eval a.input [] t = some false) (sp : Span m a.input t s) :
    n*n ≤ 512 * (t * message m.q s) * n.log2 :=
  a.good.peak m (a.control ok) yes t s ⟨sp.storage,reject⟩

theorem rejection {m : Machine} {p : Bound} (dec : Decides m p LanguageOfCNF)
    {t : Nat} {b : Bool} (run : m.eval a.input [] t = some b) :
    m.eval a.input [] t = some false := by
  obtain ⟨v,ref,ok⟩ := dec a.input
  have eq := unique_answer run ref
  cases b with
  | false => exact run
  | true => exact False.elim (a.no ((language_iff_sat _).mp (ok.mpr eq.symm)))

theorem local_cost {s : Scheme} (hs : s ∈ ss)
    {m : Machine} (ok : Eligible m n) (yes : AcceptsYes m n)
    {t : Nat} (reject : m.eval a.input [] t = some false)
    {w : Nat → Nat} (cost : Covers s m a.input (2*clock m n a.k) t {state := m.start} w) :
    depth a.k * middle a.k n ≤ capped (depth a.k) w (a.visits m t) := by
  have h := local_bound a.scale a.good.member (a.good.long s hs) (a.control ok) yes
    reject (boundaries a.k n) (fun _ hp => hp) (List.nodup_range' 1) cost
  rwa [boundaries,List.length_range'] at h

end Sample
end PvsNP.Trimmed
