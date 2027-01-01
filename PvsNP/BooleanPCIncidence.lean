import PvsNP.BooleanPCSupportPeel
import PvsNP.FiniteSampling

/-! The boundary expansion failure of a small set of clauses
forces its entire neighborhood to be small. Incidences are
counted once per clause position, even if a literal repeats. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open FiniteSampling

def occursB (f : Formula) (j x : Nat) : Bool :=
  (clauseAt f j).any fun l => l.index==x

theorem occursB_iff {f : Formula} {j x : Nat} :
    occursB f j x=true ↔ Occurs f j x := by
  simp [occursB,Occurs,List.any_eq_true]

def incidence (f : Formula) (s : List Nat) (x : Nat) : Nat :=
  (s.filter fun j => occursB f j x).length

def neighbors (n : Nat) (f : Formula) (s : List Nat) : List Nat :=
  (List.range n).filter fun x => 0<incidence f s x

theorem incidence_pos {f : Formula} {s : List Nat} {x : Nat} :
    0<incidence f s x ↔ InObjects f s x := by
  constructor
  · intro h
    have ne : (s.filter fun j => occursB f j x)≠[] := by
      intro e
      simp [incidence,e] at h
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨mem,occ⟩ := List.mem_filter.mp hj
    exact ⟨j,mem,occursB_iff.mp occ⟩
  · rintro ⟨j,hj,occ⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hj,occursB_iff.mpr occ⟩)

theorem mem_neighbors {n : Nat} {f : Formula} {s : List Nat} {x : Nat} :
    x∈neighbors n f s ↔ x<n ∧ InObjects f s x := by
  simp [neighbors,incidence_pos]

theorem incidence_one {f : Formula} {s : List Nat} {x : Nat} (nd : s.Nodup) :
    incidence f s x=1 ↔ BoundaryVar f s x := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := List.length_eq_one_iff.mp h
    have jmem : j∈s.filter (fun j => occursB f j x) := by simp [e]
    obtain ⟨m,o⟩ := List.mem_filter.mp jmem
    refine ⟨j,m,occursB_iff.mp o,?_⟩
    intro k hk ko
    have hh : k∈s.filter (fun j => occursB f j x) := List.mem_filter.mpr ⟨hk,occursB_iff.mpr ko⟩
    simpa [e] using hh
  · rintro ⟨j,hj,occ,unique⟩
    let l := s.filter (fun j => occursB f j x)
    have ndl : l.Nodup := List.Pairwise.filter _ nd
    have sub : l⊆[j] := by
      intro k hk
      obtain ⟨km,ko⟩ := List.mem_filter.mp hk
      simp [unique k km (occursB_iff.mp ko)]
    have le := ndl.length_le_of_subset sub
    have pos : 0<l.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hj,occursB_iff.mpr occ⟩)
    change l.length=1
    simp at le
    omega

theorem boundary_count_filter {n : Nat} {f : Formula} {s : List Nat} (nd : s.Nodup) :
    boundaryList n f s=(List.range n).filter fun x => incidence f s x==1 := by
  classical
  unfold boundaryList
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp [incidence_one nd]

theorem clause_incidence_le (n : Nat) (f : Formula) (j : Nat) :
    ((List.range n).filter fun x => occursB f j x).length≤(clauseAt f j).length := by
  have nd : ((List.range n).filter fun x => occursB f j x).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  have sub : (List.range n).filter (fun x => occursB f j x) ⊆ (clauseAt f j).map Literal.index := by
    intro x hx
    obtain ⟨_,h⟩ := List.mem_filter.mp hx
    obtain ⟨l,hl,e⟩ := occursB_iff.mp h
    exact List.mem_map.mpr ⟨l,hl,e⟩
  simpa using nd.length_le_of_subset sub

theorem incidence_sum {n : Nat} {f : Formula} {s : List Nat} {w : Nat}
    (width : ∀ j∈s,(clauseAt f j).length≤w) :
    ((List.range n).map fun x => incidence f s x).sum≤s.length*w := by
  have eq : ((List.range n).map fun x => incidence f s x).sum=
      (s.map fun j => ((List.range n).filter fun x => occursB f j x).length).sum := by
    simp only [incidence,←sum_indicator]
    exact sum_swap _ _ _
  rw [eq,←sum_const s w]
  exact sum_le_sum _ _ _ (fun j hj => Nat.le_trans (clause_incidence_le n f j) (width j hj))

theorem sum_double {α : Type} (xs : List α) (p : α → Nat) :
    (xs.map fun x => 2*p x).sum=2*(xs.map p).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem two_neighbors_le {n w : Nat} {f : Formula} {s : List Nat} (nd : s.Nodup)
    (width : ∀ j∈s,(clauseAt f j).length≤w) :
    2*(neighbors n f s).length≤w*s.length+(boundaryList n f s).length := by
  have le := sum_le_sum (List.range n)
    (fun x => 2*indicator (decide (0<incidence f s x)))
    (fun x => incidence f s x+indicator (incidence f s x==1))
    (by intro x _
        cases h : incidence f s x with
        | zero => simp [indicator]
        | succ k =>
          cases k with
          | zero => simp [indicator]
          | succ k => simp [indicator])
  rw [sum_double,sum_indicator,FiniteSampling.sum_add,sum_indicator,←boundary_count_filter nd] at le
  have bound := incidence_sum (n := n) width
  change ((List.range n).map (incidence f s)).sum≤s.length*w at bound
  change 2*(neighbors n f s).length≤_ at le
  rw [Nat.mul_comm w]
  omega

/-- Failure of the ratio 1/2 at width at most three implies
strictly fewer than 7k/4 neighbors (integer form). -/
theorem failed_half_small_neighbors {n : Nat} {f : Formula} {s : List Nat}
    (nd : s.Nodup) (width : ∀ j∈s,(clauseAt f j).length≤3)
    (bad : 2*(boundaryList n f s).length<s.length) :
    4*(neighbors n f s).length<7*s.length := by
  have le := two_neighbors_le (n := n) nd width
  omega

theorem all_occurrences_in_neighbors {n : Nat} {f : Formula} {s : List Nat}
    (bd : BooleanPolynomial.Bounded n f) (inRange : ∀ j∈s,j<f.length)
    {j : Nat} (hj : j∈s) {l : Literal} (hl : l∈clauseAt f j) :
    l.index∈neighbors n f s := by
  apply mem_neighbors.mpr
  exact ⟨bd _ (clause_at_mem (inRange j hj)) l hl,⟨j,hj,l,hl,rfl⟩⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
