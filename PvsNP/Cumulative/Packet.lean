import PvsNP.TimeSpace.Counting

/-!
A crossing message can pay for the radius currently occupied by
nonblank work symbols. Prefix a fixed-size mark by a unary radius.
This gives a uniquely parsable concatenation even if radii change
from crossing to crossing.
-/
set_option autoImplicit false
namespace PvsNP.Cumulative
open TimeSpace Locality
variable {q r R : Nat}

theorem least_exists (P : Nat → Prop) (x : Nat) (hx : P x) :
    ∃ n, P n ∧ ∀ i, P i → n ≤ i := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases smaller : ∃ i < x, P i
    · obtain ⟨i,lt,h⟩ := smaller
      exact ih i lt h
    · exact ⟨x,hx,fun i h => Nat.le_of_not_gt (fun lt => smaller ⟨i,lt,h⟩)⟩

/-- Translate the head to zero and fill the unrecorded exterior
    with blanks. This is defined for every finite mark. -/
def centered (u : Mark q R) : Config q where
  state := u.1
  work := fun z => if h : -(R : Int) ≤ z ∧ z ≤ R then
    u.2 ⟨(z+R).toNat,by omega⟩ else none

theorem centered_stored (u : Mark q R) : Stored R (centered u) := by
  intro z outside
  simp [centered,show ¬ (-(R : Int) ≤ z ∧ z ≤ R) by omega]

theorem centered_exact (u : Mark q R) : mark R (centered u) = u := by
  refine Prod.ext rfl ?_
  funext i
  change (centered u).work (0 + ((i.val : Int)-R)) = u.2 i
  simp only [Int.zero_add,centered]
  split
  · apply congrArg u.2
    apply Fin.ext
    simp
  · omega

theorem centered_window (c : Config q) (R : Nat) {z : Int}
    (lo : -(R : Int) ≤ z) (hi : z ≤ R) :
    (centered (mark R c)).work z = c.work (c.head+z) := by
  have eq : window R (centered (mark R c)).work 0 = window R c.work c.head :=
    congrArg Prod.snd (centered_exact (mark R c))
  simpa only [Int.zero_add] using close_of_window eq z lo hi

theorem centered_small {c : Config q} (R : Nat) (small : Stored r c) :
    Stored r (centered (mark R c)) := by
  intro z outside
  by_cases h : z < -(R : Int) ∨ (R : Int) < z
  · exact centered_stored _ z h
  · change (centered (mark R c)).work (0+z) = none
    rw [Int.zero_add,centered_window _ _ (by omega) (by omega),small z outside]

noncomputable def radius (u : Mark q R) :=
  Classical.choose (least_exists (fun n => Stored n (centered u)) R (centered_stored u))

theorem radius_spec (u : Mark q R) :
    Stored (radius u) (centered u) ∧ ∀ i, Stored i (centered u) → radius u ≤ i :=
  Classical.choose_spec (least_exists (fun n => Stored n (centered u)) R (centered_stored u))

theorem radius_le {c : Config q} (R : Nat) (small : Stored r c) :
    radius (mark R c) ≤ r := (radius_spec _).2 _ (centered_small R small)

theorem shrink_inj {u v : Mark q R} (hu : Stored r (centered u)) (hv : Stored r (centered v))
    (same : mark r (centered u) = mark r (centered v)) : u = v := by
  have w : window r (centered u).work 0 = window r (centered v).work 0 :=
    congrArg Prod.snd same
  have eq : (centered u).work = (centered v).work := by
    funext z
    rw [←Int.zero_add z]
    by_cases h : z < -(r : Int) ∨ (r : Int) < z
    · exact (hu z h).trans (hv z h).symm
    · exact close_of_window w z (by omega) (by omega)
  have se := congrArg Prod.fst same
  have top : mark R (centered u) = mark R (centered v) :=
    Prod.ext se (congrArg (fun t => window R t 0) eq)
  rwa [centered_exact,centered_exact] at top

open Classical in
theorem index_bound (u : Mark q r) : (alphabet q r).idxOf u < (Lookup.vectors (message q r)).length := by
  have h := List.idxOf_lt_length_iff.mpr (mem_alphabet u)
  rw [alphabet_length] at h
  have b := choices_bound q r
  rw [Lookup.vectors_length]
  unfold choices at b
  omega

open Classical in
noncomputable def fixed (u : Mark q r) : Bits :=
  (Lookup.vectors (message q r))[(alphabet q r).idxOf u]'(index_bound u)

theorem fixed_length (u : Mark q r) : (fixed u).length = message q r :=
  (Lookup.mem_vectors ..).mp (List.getElem_mem (index_bound u))

theorem fixed_inj {u v : Mark q r} (h : fixed u = fixed v) : u = v := by
  classical
  have e := (Lookup.vectors_nodup (message q r)).getElem_inj.mp h
  have hu := List.idxOf_lt_length_iff.mpr (mem_alphabet u)
  have hv := List.idxOf_lt_length_iff.mpr (mem_alphabet v)
  have a := congrArg (fun i => (alphabet q r)[i]?) e
  rw [List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hv,List.getElem_idxOf,List.getElem_idxOf] at a
  exact Option.some.inj a

def header (n : Nat) : Bits := List.replicate n true ++ [false]

theorem header_prefix {a b : Nat} {x y : Bits}
    (eq : header a ++ x = header b ++ y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero => cases b <;> simp [header,List.replicate_succ] at eq ⊢ <;> assumption
  | succ a ih =>
    cases b with
    | zero => simp [header,List.replicate_succ] at eq
    | succ b =>
      have h : header a ++ x = header b ++ y := (List.cons.inj (by
        simpa only [header,List.replicate_succ,List.cons_append] using eq :
          true :: (header a ++ x) = true :: (header b ++ y))).2
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

noncomputable def packet (u : Mark q R) : Bits :=
  header (radius u) ++ fixed (mark (radius u) (centered u))

theorem packet_length (u : Mark q R) :
    (packet u).length = q.log2 + 5*radius u + 5 := by
  rw [packet,List.length_append,fixed_length,header,List.length_append,List.length_replicate]
  simp only [List.length_cons,List.length_nil,message]
  omega

theorem packet_prefix {u v : Mark q R} {x y : Bits}
    (eq : packet u ++ x = packet v ++ y) : u = v ∧ x = y := by
  rw [packet,packet,List.append_assoc,List.append_assoc] at eq
  obtain ⟨len,h⟩ := header_prefix eq
  rw [len] at h
  have same := List.append_inj_left h (by rw [fixed_length,fixed_length])
  have hu := (radius_spec u).1
  rw [len] at hu
  exact ⟨shrink_inj hu (radius_spec v).1 (fixed_inj same),
    List.append_cancel_left (same ▸ h)⟩

theorem packets_inj {xs ys : List (Mark q R)}
    (h : xs.flatMap packet = ys.flatMap packet) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons v vs =>
      have := congrArg List.length h
      simp [packet_length] at this
      omega
  | cons u us ih =>
    cases ys with
    | nil =>
      have := congrArg List.length h
      simp [packet_length] at this
    | cons v vs =>
      rw [List.flatMap_cons,List.flatMap_cons] at h
      obtain ⟨rfl,e⟩ := packet_prefix h
      exact congrArg (List.cons _) (ih e)

end PvsNP.Cumulative
