import PvsNP.CutRank.Terminals
import PvsNP.CutRank.Grid

/-!
Every surviving domain factors across every variable partition.
The partition witnessing a lower bound need not coincide with the
row order used in the signed recursion.
-/
set_option autoImplicit false
namespace PvsNP.CutRank
open CNF CNF.DecisionDiagram CNF.DecisionDiagram.Branching
open CNF.DecisionDiagram.Branching.CoverTable
open CNF.DecisionDiagram.Branching.CoverTable.Signed

def onSide (vars : List Nat) (w : Bits) : List Nat → Box → Bool
  | [], [] => true
  | i::is, d::ds =>
      (if i ∈ vars then permitted d (InterfaceTable.decode vars w i) else true) &&
        onSide vars w is ds
  | _, _ => false

theorem fits_split {order pre post : List Nat} (parts : order ⊆ pre ++ post)
    (disj : ∀ i ∈ post, i ∉ pre) (a : Nat → Bool) (ds : Box) :
    fits ds (order.map a) =
      (onSide pre (pre.map a) order ds && onSide post (post.map a) order ds) := by
  induction order generalizing ds with
  | nil => cases ds <;> rfl
  | cons i is ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      have tail : is ⊆ pre ++ post := fun _ h => parts (List.mem_cons_of_mem _ h)
      have here := List.mem_append.mp (parts (List.mem_cons_self ..))
      rw [List.map_cons,fits,ih tail,onSide,onSide]
      rcases here with hp | hq
      · have no : i ∉ post := fun h => disj i h hp
        simp [hp,no,InterfaceTable.decode_map pre a i hp,Bool.and_assoc]
      · simp [hq,disj i hq,InterfaceTable.decode_map post a i hq,
          Bool.and_assoc,Bool.and_comm]

def boxTerm (order pre post : List Nat) (c : Box → Int) (d : Box) : Term Bits Bits Int :=
  ⟨fun x => c d * indicator (onSide pre x order d),
   fun y => indicator (onSide post y order d)⟩

theorem box_value {order pre post : List Nat} (parts : order ⊆ pre ++ post)
    (disj : ∀ i ∈ post, i ∉ pre) (c : Box → Int) (pool : List Box) (a : Nat → Bool) :
    value (pool.map (boxTerm order pre post c)) (pre.map a) (post.map a) =
      combine c (order.map a) pool := by
  induction pool with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,value,ih,combine,fits_split parts disj,indicator_and]
    simp only [boxTerm,Int.mul_assoc]

def BoxSupport (order : List Nat) (pool : List Box) (c : Box → Int) (f : Formula) : Prop :=
  ∀ a : Nat → Bool, combine c (order.map a) pool ≠ 0 ↔ Residual.satisfies a f

theorem box_support_lower {order : List Nat} {pool : List Box} {c : Box → Int}
    {es ms : List Edge}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (apart : ∀ i ∈ rights ms, i ∉ lefts ms) (ind : Induced es ms)
    (correct : BoxSupport order pool c (graphFormula es)) :
    2^ms.length ≤ (pool.filter fun d => c d != 0).length := by
  let pre := lefts ms
  let post := rights ms ++ order.filter (fun i => !(pre.contains i))
  have parts : order ⊆ pre ++ post := by
    intro i hi
    by_cases h : i ∈ pre
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_filter.mpr
        ⟨hi,by simp [h]⟩))
  have disj : ∀ i ∈ post, i ∉ pre := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact apart i h
    · simpa using (List.mem_filter.mp h).2
  have ac : Across pre post ms := fun e he =>
    ⟨List.mem_map.mpr ⟨e,he,rfl⟩,List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)⟩
  let active := pool.filter (fun d => c d != 0)
  have rep : Supports (active.map (boxTerm order pre post c)) (graphFormula es) pre post := by
    intro a
    rw [box_value parts disj]
    unfold active
    rw [discard_zero]
    exact correct a
  simpa using induced_matching integers _ ln rn ac disj ind rep

/-- Distinct domains at the unblocked depth-zero calls, before
    eliminating the ones with vanishing net coefficient. -/
def distinct (f : Formula) (order : List Nat) : List Box :=
  let rs := compile f order
  (terminals f.length rs (fullDomains rs)).eraseDups

def nodes (f : Formula) (order : List Nat) : Nat :=
  let rs := compile f order
  (fastStats f.length rs (fullDomains rs)).2

theorem distinct_nodes (f : Formula) (order : List Nat) :
    2 * (distinct f order).length ≤ nodes f order + 1 := by
  let rs := compile f order
  let leaves := terminals f.length rs (fullDomains rs)
  have sub : leaves.eraseDups ⊆ leaves := fun _ h => List.mem_eraseDups.mp h
  exact Nat.le_trans (Nat.mul_le_mul_left 2
    (List.Nodup.length_le_of_subset (nodup_unique leaves) sub))
    (terminals_nodes f.length rs (fullDomains rs))

theorem distinct_support {f : Formula} {order : List Nat} (covers : Covers f order) :
    ∃ c : Box → Int, BoxSupport order (distinct f order) c f := by
  let rs := compile f order
  obtain ⟨c,hc⟩ := terminal_profile (ds := fullDomains rs)
    (compile_rectangular f order) (by simp [fullDomains,rs])
    (distinct f order) (nodup_unique _) (fun _ h => List.mem_eraseDups.mpr h)
  refine ⟨c,fun a => ?_⟩
  have len : (order.map a).length = (compile f order).length := by simp [compile]
  rw [hc _ len,profile,fits_full len,Bool.true_and,←accepts_assignment covers a]
  cases accepts f.length (compile f order) (order.map a) <;> simp [indicator]

/-- Every covering row list and every semantically equivalent formula.
    In particular, reordering or duplicating clauses cannot evade this
    bound on the two-guard recursion. -/
theorem matching_terminals {f : Formula} {order : List Nat} {es ms : List Edge}
    (ln : (lefts ms).Nodup) (rn : (rights ms).Nodup)
    (apart : ∀ i ∈ rights ms, i ∉ lefts ms) (ind : Induced es ms)
    (eq : ∀ a, Residual.satisfies a f ↔ Residual.satisfies a (graphFormula es))
    (covers : Covers f order) :
    2^ms.length ≤ (distinct f order).length ∧
    2^(ms.length+1) ≤ nodes f order + 1 := by
  obtain ⟨c,correct⟩ := distinct_support covers
  have rep : BoxSupport order (distinct f order) c (graphFormula es) :=
    fun a => (correct a).trans (eq a)
  have bound := Nat.le_trans (box_support_lower ln rn apart ind rep)
    (List.length_filter_le ..)
  exact ⟨bound,by rw [Nat.pow_succ]; have := distinct_nodes f order; omega⟩

end PvsNP.CutRank
