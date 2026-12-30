import PvsNP.Sparse.Gaps

/-!
Scan relative work locations in the order 0,-1,+1,-2,+2,... .
The view is exact at any sufficient radius. Extending the window
past the support adds only trailing blanks. Space here counts
distinct nonblank cells, regardless of their separation.
-/
set_option autoImplicit false
namespace PvsNP.Sparse
open Cumulative TimeSpace Locality
variable {q R : Nat}

def offset (i : Nat) : Int :=
  if i%2 = 0 then (i/2 : Nat) else -((i/2 : Nat) : Int) - 1

theorem offset_inj {i j : Nat} (e : offset i = offset j) : i = j := by
  unfold offset at e
  split at e <;> split at e <;> omega

theorem offset_range {i r : Nat} :
    -(r : Int) ≤ offset i ∧ offset i ≤ r ↔ i < 2*r+1 := by
  unfold offset
  split <;> omega

theorem offset_onto (z : Int) : ∃ i, offset i = z := by
  by_cases h : 0 ≤ z
  · exact ⟨2*z.toNat,by unfold offset; split <;> omega⟩
  · exact ⟨2*(-z).toNat-1,by unfold offset; split <;> omega⟩

def cells (c : Config q) (r : Nat) :=
  (List.range (2*r+1)).map fun i => c.head + offset i

theorem cells_nodup (c : Config q) (r : Nat) : (cells c r).Nodup := by
  apply Lookup.map_unique List.nodup_range
  intro i _ j _ e
  exact offset_inj (by omega)

theorem cell_mem {c : Config q} {z : Int} {r : Nat} (small : Stored r c)
    (live : c.work z ≠ none) : z ∈ cells c r := by
  obtain ⟨i,e⟩ := offset_onto (z - c.head)
  have hi : i < 2*r+1 := by
    apply offset_range.mp
    apply Classical.byContradiction
    intro out
    exact live (by rw [←show c.head + offset i = z by omega]; exact small _ (by omega))
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,by omega⟩

def support (c : Config q) (r : Nat) :=
  (cells c r).filter (fun z => (c.work z).isSome)

/-- No list of distinct currently nonblank cells is longer than s. -/
def Few (s : Nat) (c : Config q) : Prop :=
  ∀ zs : List Int, zs.Nodup → (∀ z ∈ zs, c.work z ≠ none) → zs.length ≤ s

theorem support_bound {s : Nat} {c : Config q} (few : Few s c) (r : Nat) :
    (support c r).length ≤ s := by
  apply few _ ((cells_nodup c r).filter _)
  intro z hz
  have h := (List.mem_filter.mp hz).2
  intro e
  simp [e] at h

theorem support_exact {c : Config q} {r : Nat} (small : Stored r c) :
    Few (support c r).length c := by
  intro zs nd live
  apply nd.length_le_of_subset
  intro z hz
  have h := live z hz
  exact List.mem_filter.mpr ⟨cell_mem small h,by cases e : c.work z <;> simp_all⟩

def scan (c : Config q) (N : Nat) :=
  (List.range N).map fun i => c.work (c.head + offset i)

theorem scan_count (c : Config q) (r : Nat) :
    (runs 0 (scan c (2*r+1))).length = (support c r).length := by
  have e : scan c (2*r+1) = (cells c r).map c.work := by
    simp [scan,cells,List.map_map,Function.comp_def]
  rw [runs_count,e,List.filter_map,List.length_map]
  rfl

theorem trailing {c : Config q} {r : Nat} (small : Stored r c) (N : Nat) :
    runs 0 (scan c N) = runs 0 (scan c (min (2*r+1) N)) := by
  by_cases h : N ≤ 2*r+1
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega)]
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (by omega : 2*r+1 ≤ N)
    rw [e,scan,List.range_add,List.map_append]
    have blank : ((List.range m).map (fun i => 2*r+1+i)).map
        (fun i => c.work (c.head + offset i)) =
        List.replicate ((List.range m).map (fun i => 2*r+1+i)).length none := by
      apply List.map_eq_replicate_iff.mpr
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      have out := mt (offset_range (i := 2*r+1+j) (r := r)).mp (by omega)
      exact small _ (by omega)
    rw [blank,runs_trailing]
    rfl

def tape (u : Mark q R) := scan (centered u) (2*R+1)

theorem tape_exact (c : Config q) (R : Nat) :
    tape (mark R c) = scan c (2*R+1) := by
  apply List.map_congr_left
  intro i hi
  obtain ⟨lo,high⟩ := offset_range.mpr (List.mem_range.mp hi)
  change (centered (mark R c)).work (0+offset i) = _
  rw [Int.zero_add,centered_window _ _ lo high]

theorem tape_inj {u v : Mark q R} (state : u.1 = v.1)
    (eq : runs 0 (tape u) = runs 0 (tape v)) : u = v := by
  have he := runs_inj (by simp [tape,scan]) eq
  have same : (centered u).work = (centered v).work := by
    funext z
    by_cases out : z < -(R : Int) ∨ (R : Int) < z
    · have a := centered_stored u z out
      have b := centered_stored v z out
      simpa only [centered,Int.zero_add] using a.trans b.symm
    · obtain ⟨i,rfl⟩ := offset_onto z
      have hi : i < 2*R+1 := offset_range.mp (by omega)
      have e := List.map_eq_map_iff.mp he i (List.mem_range.mpr hi)
      simpa only [centered,Int.zero_add] using e
  have w : mark R (centered u) = mark R (centered v) :=
    Prod.ext state (congrArg (fun t => window R t 0) same)
  rwa [centered_exact,centered_exact] at w

theorem tape_cost {c : Config q} {r s : Nat} (small : Stored r c)
    (few : Few s c) (h R : Nat) :
    (pack h (runs 0 (tape (mark R c)))).length ≤ 1 + (h+3)*s + (2*r+1)/2^h := by
  rw [tape_exact]
  have count := scan_count c R
  have le := support_bound few R
  have cut := trailing small (2*R+1)
  rw [cut]
  apply Nat.le_trans (encode_bound ..)
  apply Nat.add_le_add
  · rw [←cut,count]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  · simp only [scan,List.length_map,List.length_range]
    exact Nat.div_le_div_right (Nat.min_le_left ..)

end PvsNP.Sparse
