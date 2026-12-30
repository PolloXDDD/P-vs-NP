import PvsNP.GridGeometry

/-! An explicit uniform lower bound for exact ordered diagrams of
square-grid positive CNF. A balanced cut contains at least n/8
parallel, non-touching crossing edges. The argument constructs the
induced matching directly, avoiding a degree-based constant loss. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Grid

def chooseCrossing (n : Nat) (a : Nat → Bool) (v : Bool) (r : Nat) : Nat :=
  ((List.range (n-1)).find? fun c =>
    colorAt n a v r c != colorAt n a v r (c+1)).getD 0

theorem chosen_crossing {n : Nat} {a : Nat → Bool} {v : Bool} {r : Nat}
    (h : lineMixed n (colorAt n a v) r=true) :
    chooseCrossing n a v r+1<n ∧
      colorAt n a v r (chooseCrossing n a v r)≠
      colorAt n a v r (chooseCrossing n a v r+1) := by
  obtain ⟨c,hc,ne⟩ := mixed_crossing h
  unfold chooseCrossing
  let p := fun c => colorAt n a v r c != colorAt n a v r (c+1)
  change ((List.range (n-1)).find? p).getD 0+1<n ∧ _
  cases e : (List.range (n-1)).find? p with
  | none =>
    have bad := (List.find?_eq_none.mp e) c (List.mem_range.mpr (by omega))
    exact False.elim (bad (by simp [p,ne]))
  | some j =>
    have mem := List.mem_of_find?_eq_some e
    have lt := List.mem_range.mp mem
    have yes := List.find?_some e
    refine ⟨by simp; omega,?_⟩
    simpa [p] using yes

def orientedEdge (n : Nat) (a : Nat → Bool) (v : Bool) (r : Nat) : Edge :=
  let c := chooseCrossing n a v r
  let e := axisEdge n v r c
  if a e.1 then e else (e.2,e.1)

theorem oriented_spec {n : Nat} {a : Nat → Bool} {v : Bool} {r : Nat}
    (hr : r<n) (hm : lineMixed n (colorAt n a v) r=true) :
    let e := orientedEdge n a v r
    (e∈edges n ∨ (e.2,e.1)∈edges n) ∧
    a e.1=true ∧ a e.2=false ∧
    axisIndex n v e.1=r ∧ axisIndex n v e.2=r := by
  obtain ⟨hc,ne⟩ := chosen_crossing hm
  let c := chooseCrossing n a v r
  let x := lineCell n v r c
  let y := lineCell n v r (c+1)
  have hx : axisIndex n v x=r := line_index v hr (by omega)
  have hy : axisIndex n v y=r := line_index v hr hc
  have mem : (x,y)∈edges n := axis_mem hr hc
  have diff : a x≠a y := ne
  change let e := if a x then (x,y) else (y,x)
    (e∈edges n ∨ (e.2,e.1)∈edges n) ∧ a e.1=true ∧ a e.2=false ∧
      axisIndex n v e.1=r ∧ axisIndex n v e.2=r
  cases ax : a x <;> cases ay : a y <;> simp [ax,ay] at diff ⊢
  · exact ⟨.inr mem,hy,hx⟩
  · exact ⟨.inl mem,hx,hy⟩

end PvsNP.CNF.DecisionDiagram.Grid

namespace PvsNP.CNF.DecisionDiagram.Grid

theorem cell_lt {n r c : Nat} (hr : r<n) (hc : c<n) : cell n r c<n*n := by
  have h := Nat.mul_le_mul_left n (show r+1≤n by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold cell
  omega

theorem line_cell_lt {n r c : Nat} (v : Bool) (hr : r<n) (hc : c<n) :
    lineCell n v r c<n*n := by
  cases v
  · exact cell_lt hr hc
  · exact cell_lt hc hr

theorem edge_endpoints {n : Nat} {e : Edge} (h : e∈edges n) :
    e.1<n*n ∧ e.2<n*n := by
  obtain ⟨v,r,c,hr,hc,rfl⟩ := edge_spec h
  exact ⟨line_cell_lt v hr (by omega),line_cell_lt v hr hc⟩

def selected (n : Nat) (a : Nat → Bool) (v p : Bool) : List Edge :=
  (parityLines (mixedLines n (colorAt n a v)) p).map (orientedEdge n a v)

theorem row_spec {n : Nat} {a : Nat → Bool} {v p : Bool} {r : Nat}
    (h : r∈parityLines (mixedLines n (colorAt n a v)) p) :
    r<n ∧ lineMixed n (colorAt n a v) r=true ∧ (r%2==0)=p := by
  obtain ⟨h,parity⟩ := List.mem_filter.mp h
  obtain ⟨hr,hm⟩ := List.mem_filter.mp h
  exact ⟨List.mem_range.mp hr,hm,by simpa using parity⟩

theorem selected_independent (n : Nat) (a : Nat → Bool) (v p : Bool) :
    (selected n a v p).Pairwise (fun e f => conflicts (edges n) e f=false) := by
  unfold selected
  rw [List.pairwise_map]
  have nd : (parityLines (mixedLines n (colorAt n a v)) p).Nodup :=
    (List.nodup_range.filter _).filter _
  apply List.Pairwise.imp_of_mem (R := fun r s : Nat => r≠s) _ nd
  intro r s hr hs ne
  obtain ⟨rlt,rm,rp⟩ := row_spec hr
  obtain ⟨slt,sm,sp⟩ := row_spec hs
  have far := same_parity_far ne (rp.trans sp.symm)
  obtain ⟨_,_,_,r1,r2⟩ := oriented_spec rlt rm
  obtain ⟨_,_,_,s1,s2⟩ := oriented_spec slt sm
  unfold conflicts
  have h11 := far_not_near v (show
    axisIndex n v (orientedEdge n a v r).1+1<axisIndex n v (orientedEdge n a v s).1 ∨
    axisIndex n v (orientedEdge n a v s).1+1<axisIndex n v (orientedEdge n a v r).1 by
      rw [r1,s1]; exact far)
  have h12 := far_not_near v (show
    axisIndex n v (orientedEdge n a v r).1+1<axisIndex n v (orientedEdge n a v s).2 ∨
    axisIndex n v (orientedEdge n a v s).2+1<axisIndex n v (orientedEdge n a v r).1 by
      rw [r1,s2]; exact far)
  have h21 := far_not_near v (show
    axisIndex n v (orientedEdge n a v r).2+1<axisIndex n v (orientedEdge n a v s).1 ∨
    axisIndex n v (orientedEdge n a v s).1+1<axisIndex n v (orientedEdge n a v r).2 by
      rw [r2,s1]; exact far)
  have h22 := far_not_near v (show
    axisIndex n v (orientedEdge n a v r).2+1<axisIndex n v (orientedEdge n a v s).2 ∨
    axisIndex n v (orientedEdge n a v s).2+1<axisIndex n v (orientedEdge n a v r).2 by
      rw [r2,s2]; exact far)
  rw [h11,h12,h21,h22]
  rfl

theorem selected_edges {n : Nat} {a : Nat → Bool} {v p : Bool} {e : Edge}
    (he : e∈selected n a v p) :
    (e∈edges n ∨ (e.2,e.1)∈edges n) ∧ a e.1=true ∧ a e.2=false := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨lt,m,_⟩ := row_spec hr
  obtain ⟨mem,x,y,_,_⟩ := oriented_spec lt m
  exact ⟨mem,x,y⟩

theorem selected_across {n : Nat} {pre post : List Nat} {v p : Bool}
    (cover : ∀ i<n*n, i∈pre ∨ i∈post) :
    Across pre post (selected n (fun i => pre.contains i) v p) := by
  intro e he
  obtain ⟨mem,yes,no⟩ := selected_edges he
  have lt : e.2<n*n := by
    rcases mem with h | h
    · exact (edge_endpoints h).2
    · exact (edge_endpoints h).1
  refine ⟨List.contains_iff_mem.mp yes,?_⟩
  rcases cover e.2 lt with h | h
  · have bad := List.contains_iff_mem.mpr h
    rw [no] at bad
    contradiction
  · exact h

theorem selected_width {w n : Nat} (d : Diagram w)
    (pre post : List Nat) (v p : Bool)
    (cover : ∀ i<n*n, i∈pre ∨ i∈post)
    (disjoint : ∀ i∈post, i∉pre)
    (correct : RepresentsGraph d (edges n) pre post) :
    2^(selected n (fun i => pre.contains i) v p).length≤w := by
  have indep := selected_independent n (fun i => pre.contains i) v p
  exact induced_matching_width d (edges n) _ pre post
    (independent_lefts indep) (independent_rights indep)
    (selected_across cover) disjoint
    (independent_induced indep (fun _ h => (selected_edges h).1) (loopless n)) correct

/-- Uniform exponential-in-side-length lower bound, independent of
the variable order, provided the cut is balanced and covers the grid.
The weaker balanced density 1/4 suffices. -/
theorem balanced_grid_width {w n : Nat} (d : Diagram w) (pre post : List Nat)
    (positive : 0<n)
    (balanced : Balanced n (fun i => pre.contains i))
    (cover : ∀ i<n*n, i∈pre ∨ i∈post)
    (disjoint : ∀ i∈post, i∉pre)
    (correct : RepresentsGraph d (edges n) pre post) :
    ∃ k, n≤8*k ∧ 2^k≤w := by
  obtain ⟨v,h⟩ := balanced_mixed_axis positive balanced
  obtain ⟨p,hp⟩ := large_parity (mixedLines n (colorAt n (fun i => pre.contains i) v))
  let k := (selected n (fun i => pre.contains i) v p).length
  have len : k=(parityLines (mixedLines n (colorAt n (fun i => pre.contains i) v)) p).length :=
    List.length_map ..
  exact ⟨k,by omega,selected_width d pre post v p cover disjoint correct⟩

end PvsNP.CNF.DecisionDiagram.Grid
