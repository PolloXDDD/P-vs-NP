import PvsNP.GridWidth
import PvsNP.ParityExtension

/-! Close the all-orders statement by transporting a permutation of
the grid vertices to a balanced coloring at its midpoint. The
concrete CNF encoding is polynomial in the side length. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Grid

def vertices (n : Nat) : List Nat :=
  (List.range n).flatMap fun r => (List.range n).map (cell n r)

theorem vertices_mem (n i : Nat) : i∈vertices n ↔ i<n*n := by
  constructor
  · intro h
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact cell_lt (List.mem_range.mp hr) (List.mem_range.mp hc)
  · intro h
    have pos : 0<n := by cases n <;> simp_all
    have hr := (Nat.div_lt_iff_lt_mul pos).mpr h
    have hc := Nat.mod_lt i pos
    exact List.mem_flatMap.mpr ⟨i/n,List.mem_range.mpr hr,
      List.mem_map.mpr ⟨i%n,List.mem_range.mpr hc,Nat.div_add_mod i n⟩⟩

theorem vertices_nodup (n : Nat) : (vertices n).Nodup := by
  have helper (rs : List Nat) (nd : rs.Nodup) :
      (rs.flatMap fun r => (List.range n).map (cell n r)).Nodup := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨no,tailNd⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih tailNd,?_⟩
      · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
        apply List.Pairwise.imp_of_mem (R := fun c d : Nat => c≠d) _ List.nodup_range
        intro c d hc hd ne eq
        apply ne
        have h := congrArg (fun i => i%n) eq
        rw [cell_col (List.mem_range.mp hc),cell_col (List.mem_range.mp hd)] at h
        exact h
      · intro x hx y hy eq
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
        obtain ⟨s,hs,hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
        have h := congrArg (fun i => i/n) eq
        rw [cell_row (List.mem_range.mp hc),cell_row (List.mem_range.mp hd)] at h
        exact no (h.symm ▸ hs)
  exact helper _ List.nodup_range

theorem coloredCount_vertices (n : Nat) (a : Nat → Bool) :
    coloredCount n (colorAt n a false)=( (vertices n).filter a).length := by
  have h (rs : List Nat) :
      (rs.flatMap fun r => (List.range n).filter (fun c => a (cell n r c))).length=
        (rs.flatMap fun r => ((List.range n).map (cell n r)).filter a).length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons,List.length_append,List.filter_map,List.length_map,ih]
      rfl
  rw [vertices,List.filter_flatMap]
  exact h (List.range n)

theorem coloredCount_neg_vertices (n : Nat) (a : Nat → Bool) :
    coloredCount n (fun r c => !(colorAt n a false r c))=
      ((vertices n).filter fun i => !(a i)).length :=
  coloredCount_vertices n (fun i => !(a i))

def Order (n : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ i, i∈xs ↔ i<n*n

theorem order_length {n : Nat} {xs : List Nat} (h : Order n xs) :
    xs.length=n*n := by
  have upper := List.Nodup.length_le_of_subset h.1
    (l₂ := List.range (n*n)) (fun i hi => List.mem_range.mpr ((h.2 i).mp hi))
  have lower := List.Nodup.length_le_of_subset (List.nodup_range (n := n*n))
    (l₂ := xs) (fun i hi => (h.2 i).mpr (List.mem_range.mp hi))
  simp at upper lower
  omega

theorem balanced_of_parts {n : Nat} {pre post : List Nat}
    (order : Order n (pre++post))
    (bigpre : n*n≤4*pre.length) (bigpost : n*n≤4*post.length) :
    Balanced n (fun i => pre.contains i) := by
  obtain ⟨pn,qn,disj⟩ := List.nodup_append.mp order.1
  have preCount : ((vertices n).filter (fun i => pre.contains i)).length=pre.length := by
    have eq (i : Nat) : i∈(vertices n).filter (fun i => pre.contains i) ↔ i∈pre := by
      simp only [List.mem_filter,List.contains_iff_mem,vertices_mem]
      exact ⟨And.right,fun h => ⟨(order.2 i).mp (List.mem_append_left _ h),h⟩⟩
    exact Nat.le_antisymm
      (List.Nodup.length_le_of_subset ((vertices_nodup n).filter _)
        (fun i hi => (eq i).mp hi))
      (List.Nodup.length_le_of_subset pn (fun i hi => (eq i).mpr hi))
  have postCount : ((vertices n).filter (fun i => !(pre.contains i))).length=post.length := by
    have eq (i : Nat) : i∈(vertices n).filter (fun i => !(pre.contains i)) ↔ i∈post := by
      simp only [List.mem_filter,vertices_mem]
      constructor
      · rintro ⟨h,no⟩
        rcases List.mem_append.mp ((order.2 i).mpr h) with hp | hq
        · have yes := List.contains_iff_mem.mpr hp
          rw [yes] at no
          contradiction
        · exact hq
      · intro h
        refine ⟨(order.2 i).mp (List.mem_append_right _ h),?_⟩
        cases e : pre.contains i
        · rfl
        · exact False.elim (disj i (List.contains_iff_mem.mp e) i h rfl)
    exact Nat.le_antisymm
      (List.Nodup.length_le_of_subset ((vertices_nodup n).filter _)
        (fun i hi => (eq i).mp hi))
      (List.Nodup.length_le_of_subset qn (fun i hi => (eq i).mpr hi))
  unfold Balanced
  rw [coloredCount_vertices,coloredCount_neg_vertices,preCount,postCount]
  exact ⟨bigpre,bigpost⟩

def RepresentsOrder {w : Nat} (d : Diagram w) (n : Nat) (xs : List Nat) : Prop :=
  ∀ a : Nat → Bool, eval d (xs.map a)=true ↔ Residual.satisfies a (graphFormula (edges n))

/-- All variable orders, including an order chosen separately for
each grid formula, require width exponential in the side length.
This exact statement has no graph-expansion or complexity axiom. -/
theorem grid_all_orders {w n : Nat} (d : Diagram w) (xs : List Nat)
    (hn : 2≤n) (valid : Order n xs) (correct : RepresentsOrder d n xs) :
    2^((n+7)/8)≤w := by
  let pre := xs.take (n*n/2)
  let post := xs.drop (n*n/2)
  have join : pre++post=xs := List.take_append_drop ..
  have valid' : Order n (pre++post) := by rw [join]; exact valid
  have pos : 0<n := by omega
  have len := order_length valid
  have pLen : pre.length=n*n/2 := by simp [pre,List.length_take,len,Nat.div_le_self]
  have qLen : post.length=n*n-n*n/2 := by simp [post,List.length_drop,len]
  have square : 4≤n*n := Nat.mul_le_mul hn hn
  have bigpre : n*n≤4*pre.length := by rw [pLen]; omega
  have bigpost : n*n≤4*post.length := by rw [qLen]; omega
  have cover : ∀ i<n*n, i∈pre ∨ i∈post := by
    intro i hi
    exact List.mem_append.mp ((valid'.2 i).mpr hi)
  have disjoint : ∀ i∈post, i∉pre := by
    intro i hp hq
    exact (List.nodup_append.mp valid'.1).2.2 i hq i hp rfl
  have correct' : RepresentsGraph d (edges n) pre post := by
    intro a
    rw [←List.map_append,join]
    exact correct a
  obtain ⟨k,hk,width⟩ := balanced_grid_width d pre post pos
    (balanced_of_parts valid' bigpre bigpost) cover disjoint correct'
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show (n+7)/8≤k by omega)) width

theorem grid_clause_count (n : Nat) :
    (graphFormula (edges n)).length=2*(n*(n-1)) := by
  simp [graphFormula,edge_count]

theorem grid_code_bound (n : Nat) :
    (formulaCode (graphFormula (edges n))).length≤
      (2*(n*n)+4)*(2*(2*(n*(n-1))))+2*(n*(n-1)) := by
  let f := graphFormula (edges n)
  have support : ∀ l∈f.flatten, l.index≤n*n := by
    intro l hl
    obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp hl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    have b := edge_endpoints he
    simp at hl
    rcases hl with rfl | rfl
    · exact Nat.le_of_lt b.1
    · exact Nat.le_of_lt b.2
  have bits := CNF.formula_length_le f (n*n) support
  have lit := ParityProjection.width_literal_bound f 2 (by
    intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    cases e; exact Nat.le_refl 2)
  have m : f.length=2*(n*(n-1)) := grid_clause_count n
  rw [m] at bits lit
  have b := Nat.mul_le_mul_left (2*(n*n)+4) lit
  exact Nat.le_trans bits (Nat.add_le_add_right b _)

end PvsNP.CNF.DecisionDiagram.Grid
