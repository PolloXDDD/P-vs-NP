import PvsNP.CutRank.Boxes

/-!
A dense induced matching for any product of unary domains. Divide
the top-left even square into two-by-two tiles. In each tile take
one horizontal edge, alternating top and bottom by tile column.
-/
set_option autoImplicit false
namespace PvsNP.CutRank
open CNF CNF.DecisionDiagram CNF.DecisionDiagram.Grid
open CNF.DecisionDiagram.Branching
open CNF.DecisionDiagram.Branching.CoverTable
open CNF.DecisionDiagram.Branching.CoverTable.Signed

def tileEdge (n i : Nat) : Edge :=
  let r := i / (n/2)
  let c := i % (n/2)
  axisEdge n false (2*r + c%2) (2*c)

def packed (n : Nat) : List Edge :=
  (List.range ((n/2)^2)).map (tileEdge n)

theorem packed_length (n : Nat) : (packed n).length = (n/2)^2 := by
  simp [packed]

theorem tile_bounds {n i : Nat} (hi : i < (n/2)^2) :
    2*(i / (n/2)) + (i % (n/2))%2 < n ∧ 2*(i % (n/2))+1 < n := by
  rw [Nat.pow_two] at hi
  have pos : 0 < n/2 := by
    by_cases h : n/2 = 0
    · simp [h] at hi
    · omega
  have r := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have c := Nat.mod_lt i pos
  omega

theorem packed_edges {n : Nat} {e : Edge} (he : e ∈ packed n) : e ∈ edges n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨r,c⟩ := tile_bounds (List.mem_range.mp hi)
  exact axis_mem r c

theorem edge_axis {n x y : Nat} (h : (x,y) ∈ edges n) :
    axisIndex n false x = axisIndex n false y ∨
    axisIndex n true x = axisIndex n true y := by
  obtain ⟨v,r,c,hr,hc,e⟩ := edge_spec h
  have eq : axisIndex n v x = axisIndex n v y := by
    have hx := congrArg Prod.fst e
    have hy := congrArg Prod.snd e
    change x = lineCell n v r c at hx
    change y = lineCell n v r (c+1) at hy
    rw [hx,hy,line_index v hr (by omega),line_index v hr hc]
  cases v
  · exact Or.inl eq
  · exact Or.inr eq

theorem near_axis {n x y : Nat} (h : near (edges n) x y = true) :
    axisIndex n false x = axisIndex n false y ∨
    axisIndex n true x = axisIndex n true y := by
  simp only [near,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rcases h with ((rfl | h) | h)
  · exact Or.inl rfl
  · exact edge_axis h
  · exact (edge_axis h).elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

theorem tile_coordinates {n i x : Nat} (hi : i < (n/2)^2)
    (hx : x = (tileEdge n i).1 ∨ x = (tileEdge n i).2) :
    axisIndex n false x = 2*(i / (n/2)) + (i % (n/2))%2 ∧
    2*(i % (n/2)) ≤ axisIndex n true x ∧ axisIndex n true x ≤ 2*(i % (n/2))+1 := by
  obtain ⟨r,c⟩ := tile_bounds hi
  rcases hx with rfl | rfl
  · exact ⟨line_index false r (by omega),
      by rw [show axisIndex n true (tileEdge n i).1 = 2*(i % (n/2)) from
            other_index false r (by omega)]; omega⟩
  · exact ⟨line_index false r c,
      by rw [show axisIndex n true (tileEdge n i).2 = 2*(i % (n/2))+1 from
            other_index false r c]; omega⟩

theorem tiles_far {n i j x y : Nat} (hi : i < (n/2)^2) (hj : j < (n/2)^2) (ne : i ≠ j)
    (hx : x = (tileEdge n i).1 ∨ x = (tileEdge n i).2)
    (hy : y = (tileEdge n j).1 ∨ y = (tileEdge n j).2) :
    near (edges n) x y = false := by
  cases h : near (edges n) x y with
  | false => rfl
  | true =>
    obtain ⟨rx,cx,cx'⟩ := tile_coordinates hi hx
    obtain ⟨ry,cy,cy'⟩ := tile_coordinates hj hy
    have a := near_axis h
    have b := near_close false h
    have c := near_close true h
    have col : i % (n/2) = j % (n/2) := by omega
    have row : i / (n/2) = j / (n/2) := by omega
    have e := Nat.div_add_mod i (n/2)
    rw [col,row,Nat.div_add_mod] at e
    exact False.elim (ne e.symm)

theorem packed_independent (n : Nat) :
    (packed n).Pairwise (fun e f => conflicts (edges n) e f = false) := by
  rw [packed,List.pairwise_map]
  refine List.Pairwise.imp_of_mem (R := fun i j : Nat => i ≠ j) ?_ List.nodup_range
  intro i j hi hj ne
  have h := tiles_far (n := n) (x := (tileEdge n i).1) (y := (tileEdge n j).1)
    (List.mem_range.mp hi) (List.mem_range.mp hj) ne (.inl rfl) (.inl rfl)
  have no {x y} := @tiles_far n i j x y (List.mem_range.mp hi) (List.mem_range.mp hj) ne
  rw [conflicts,h,no (.inl rfl) (.inr rfl),no (.inr rfl) (.inl rfl),
      no (.inr rfl) (.inr rfl)]
  rfl

theorem packed_apart (n : Nat) : ∀ i ∈ rights (packed n), i ∉ lefts (packed n) := by
  intro i hr hl
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp hl
  by_cases h : e = f
  · subst f; exact loopless n e (packed_edges he) eq
  · exact (conflicts_false (independent_distinct (packed_independent n) he hf h)
      _ _ (.inr rfl) (.inl rfl)).1 eq.symm

theorem packed_induced (n : Nat) : Induced (edges n) (packed n) :=
  independent_induced (packed_independent n) (fun _ h => .inl (packed_edges h)) (loopless n)

/-- Even after identical domains are merged and zero coefficients
    removed, exponentially many product boxes are necessary. -/
theorem grid_boxes {order : List Nat} {pool : List Box} {c : Box → Int} {n : Nat}
    (correct : BoxSupport order pool c (grid n)) :
    2^((n/2)^2) ≤ (pool.filter fun d => c d != 0).length := by
  have indep := packed_independent n
  simpa only [packed_length] using box_support_lower (independent_lefts indep)
    (independent_rights indep) (packed_apart n) (packed_induced n) correct

theorem grid_stats {f : Formula} {order : List Nat} {n : Nat}
    (eq : ∀ a, Residual.satisfies a f ↔ Residual.satisfies a (grid n))
    (covers : Covers f order) :
    2^((n/2)^2) ≤ (distinct f order).length ∧
    2^((n/2)^2+1) ≤ nodes f order + 1 := by
  have indep := packed_independent n
  simpa only [packed_length] using matching_terminals (independent_lefts indep)
    (independent_rights indep) (packed_apart n) (packed_induced n) eq covers

theorem grid_canonical (n : Nat) :
    2^((n/2)^2+1) ≤ nodes (grid n) (canonicalOrder (grid n)) + 1 :=
  (grid_stats (n := n) (fun _ => Iff.rfl) (canonical_covers _)).2

end PvsNP.CutRank
