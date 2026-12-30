import PvsNP.GridBalance

/-! Explicit grid graph with natural variable indices. Every edge
moves one coordinate by one and preserves the other. Consequently
edges in two distinct same-parity parallel lines cannot conflict. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Grid

def lineCell (n : Nat) (vertical : Bool) (r c : Nat) : Nat :=
  if vertical then cell n c r else cell n r c

def axisIndex (n : Nat) (vertical : Bool) (x : Nat) : Nat :=
  if vertical then x%n else x/n

theorem cell_row {n r c : Nat} (h : c<n) :
    cell n r c / n=r := by
  unfold cell
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero]

theorem cell_col {n r c : Nat} (h : c<n) :
    cell n r c % n=c := by
  unfold cell
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem line_index {n r c : Nat} (v : Bool) (hr : r<n) (hc : c<n) :
    axisIndex n v (lineCell n v r c)=r := by
  cases v
  · exact cell_row hc
  · exact cell_col hr

theorem other_index {n r c : Nat} (v : Bool) (hr : r<n) (hc : c<n) :
    axisIndex n (!v) (lineCell n v r c)=c := by
  cases v
  · exact cell_col hc
  · exact cell_row hr

def axisEdge (n : Nat) (v : Bool) (r c : Nat) : Edge :=
  (lineCell n v r c,lineCell n v r (c+1))

def axisEdges (n : Nat) (v : Bool) : List Edge :=
  (List.range n).flatMap fun r =>
    (List.range (n-1)).map fun c => axisEdge n v r c

def edges (n : Nat) : List Edge := axisEdges n false ++ axisEdges n true

theorem axis_mem {n : Nat} {v : Bool} {r c : Nat} (hr : r<n) (hc : c+1<n) :
    axisEdge n v r c ∈ edges n := by
  have h : axisEdge n v r c∈axisEdges n v :=
    List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,
      List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩⟩
  cases v with
  | false => exact List.mem_append_left _ h
  | true => exact List.mem_append_right _ h

theorem edge_spec {n : Nat} {e : Edge} (h : e∈edges n) :
    ∃ v r c, r<n ∧ c+1<n ∧ e=axisEdge n v r c := by
  have aux (v : Bool) (h : e∈axisEdges n v) :
      ∃ r c, r<n ∧ c+1<n ∧ e=axisEdge n v r c := by
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp h
    exact ⟨r,c,List.mem_range.mp hr,by have lt := List.mem_range.mp hc; omega,eq.symm⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨r,c,hr,hc,eq⟩ := aux false h
    exact ⟨false,r,c,hr,hc,eq⟩
  · obtain ⟨r,c,hr,hc,eq⟩ := aux true h
    exact ⟨true,r,c,hr,hc,eq⟩

theorem loopless (n : Nat) : ∀ e∈edges n, e.1≠e.2 := by
  intro e he eq
  obtain ⟨v,r,c,hr,hc,rfl⟩ := edge_spec he
  have h := congrArg (axisIndex n (!v)) eq
  change axisIndex n (!v) (lineCell n v r c)=
    axisIndex n (!v) (lineCell n v r (c+1)) at h
  rw [other_index v hr (by omega),other_index v hr hc] at h
  omega

theorem axis_edge_close {n : Nat} (v : Bool) {x y : Nat}
    (h : (x,y)∈edges n) :
    axisIndex n v x≤axisIndex n v y+1 ∧
      axisIndex n v y≤axisIndex n v x+1 := by
  obtain ⟨u,r,c,hr,hc,eq⟩ := edge_spec h
  have xeq := congrArg Prod.fst eq
  have yeq := congrArg Prod.snd eq
  change x=lineCell n u r c at xeq
  change y=lineCell n u r (c+1) at yeq
  subst x
  subst y
  by_cases same : v=u
  · subst v
    rw [line_index u hr (by omega),line_index u hr hc]
    omega
  · have hv : v=(!u) := by cases v <;> cases u <;> simp_all
    rw [hv,other_index u hr (by omega),other_index u hr hc]
    omega

theorem near_close {n : Nat} (v : Bool) {x y : Nat}
    (h : near (edges n) x y=true) :
    axisIndex n v x≤axisIndex n v y+1 ∧
      axisIndex n v y≤axisIndex n v x+1 := by
  simp only [near,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rcases h with ((rfl|h)|h)
  · omega
  · exact axis_edge_close v h
  · exact (axis_edge_close v h).symm

theorem far_not_near {n : Nat} (v : Bool) {x y : Nat}
    (far : axisIndex n v x+1<axisIndex n v y ∨
      axisIndex n v y+1<axisIndex n v x) :
    near (edges n) x y=false := by
  cases e : near (edges n) x y
  · rfl
  · have close := near_close v e
    omega

theorem same_parity_far {r s : Nat} (ne : r≠s)
    (parity : (r%2==0)=(s%2==0)) :
    r+1<s ∨ s+1<r := by
  have h : r%2=s%2 := by
    apply Classical.byContradiction
    intro bad
    have hr : r%2<2 := Nat.mod_lt _ (by decide)
    have hs : s%2<2 := Nat.mod_lt _ (by decide)
    have c : r%2=0 ∧ s%2=1 ∨ r%2=1 ∧ s%2=0 := by omega
    rcases c with ⟨hr,hs⟩ | ⟨hr,hs⟩ <;> simp [hr,hs] at parity
  omega

theorem axis_count (n : Nat) (v : Bool) :
    (axisEdges n v).length=n*(n-1) := by
  have h (rs : List Nat) :
      (rs.flatMap fun r => (List.range (n-1)).map fun c => axisEdge n v r c).length=
        rs.length*(n-1) := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
        List.length_cons,ih,Nat.add_mul,Nat.one_mul]
      omega
  simpa [axisEdges] using h (List.range n)

theorem edge_count (n : Nat) : (edges n).length=2*(n*(n-1)) := by
  simp only [edges,List.length_append,axis_count]
  omega

end PvsNP.CNF.DecisionDiagram.Grid
