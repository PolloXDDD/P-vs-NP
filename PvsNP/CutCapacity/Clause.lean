import PvsNP.CutCapacity.Stripe

/-!
Each clause has a self-delimiting description of at most
13k + 6 floor(I/k) bits, where I is the sum of its literal indices.
Decoding only has to recover membership, including the two signs.
-/
set_option autoImplicit false
namespace PvsNP.CutCapacity
open CNF Cumulative Trimmed

def indices (c : Clause) := (c.map Literal.index).sum

theorem index_le {l : Literal} {c : Clause} (h : l ∈ c) : l.index ≤ indices c := by
  induction c with
  | nil => contradiction
  | cons a c ih =>
    change l.index ≤ a.index + indices c
    rcases List.mem_cons.mp h with rfl | mem
    · omega
    · have := ih mem
      omega

theorem single_sum (js : List Nat) (nd : js.Nodup) (p b : Nat) :
    (js.map (fun j => if j = p then b else 0)).sum ≤ b := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    split
    next e =>
      subst j
      have h : js.map (fun z => if z = p then b else 0) = js.map (fun _ => 0) := by
        apply List.map_congr_left
        intro z hz
        exact ite_eq_right (by intro e; exact no (e ▸ hz))
      rw [h,sum_zero,Nat.add_zero]
      exact Nat.le_refl _
    · rw [Nat.zero_add]
      exact ih rest

theorem weight_sum (js : List Nat) (nd : js.Nodup) (k : Nat) (c : Clause) :
    k * (js.map (fun j => j * (bucket k j c).length)).sum ≤ indices c := by
  induction c with
  | nil => simp [bucket,indices]
  | cons l c ih =>
    have e : js.map (fun j => j * (bucket k j (l::c)).length) =
        js.map (fun j => (if j = l.index/k then l.index/k else 0) +
          j * (bucket k j c).length) := by
      apply List.map_congr_left
      intro j _
      by_cases h : j = l.index/k
      · subst j
        simp [bucket,Nat.mul_add,Nat.add_comm]
      · simp [bucket,h,Ne.symm h]
    rw [e,sum_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ (single_sum js nd _ _))
      (Nat.mul_div_le _ _)) ih

theorem geometric (a n : Nat) : ((List.range n).map (fun j => a/2^j)).sum ≤ 2*a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have e : (fun j => a/2^(j+1)) = (fun j => a/2/2^j) := by
      funext j
      rw [Nat.pow_succ',Nat.div_div_eq_div_mul]
    simp only [Function.comp_def,Nat.pow_zero,Nat.div_one,e]
    have := ih (a/2)
    omega

theorem scaled_sum (js : List Nat) (a : Nat) (f : Nat → Nat) :
    (js.map (fun j => a * f j)).sum = a * (js.map f).sum := by
  induction js with
  | nil => simp
  | cons j js ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.mul_add]

theorem ones (js : List Nat) : (js.map (fun _ => 1)).sum = js.length := by
  induction js <;> simp_all [Nat.add_comm]

theorem parts_length {k : Nat} (hk : 0 < k) (J : Nat) (c : Clause) :
    ((List.range J).flatMap fun j => part k j c).length ≤ J + 10*k + 4*(indices c/k) := by
  rw [List.length_flatMap]
  have high := sum_mono (List.range J) _ _ (fun j _ => part_length hk j c)
  rw [sum_add,sum_add,sum_add,ones,List.length_range,scaled_sum] at high
  have series := geometric (2*k) J
  have low := single_sum (List.range J) List.nodup_range 0 (6*k)
  have mass := weight_sum (List.range J) List.nodup_range k c
  rw [Nat.mul_comm] at mass
  have cost := (Nat.le_div_iff_mul_le hk).mpr mass
  omega

def blocks (k : Nat) (c : Clause) := indices c/k + 1

def token (k : Nat) (c : Clause) :=
  header (blocks k c) ++ (List.range (blocks k c)).flatMap fun j => part k j c

theorem token_length {k : Nat} (hk : 0 < k) (c : Clause) :
    (token k c).length ≤ 13*k + 6*(indices c/k) := by
  have := parts_length hk (blocks k c) c
  rw [token,List.length_append,header,List.length_append,List.length_replicate]
  simp only [blocks,List.length_cons,List.length_nil] at *
  omega

theorem parts_prefix {k : Nat} {c d : Clause} {x y : Bits} (js : List Nat)
    (eq : (js.flatMap fun j => part k j c) ++ x =
          (js.flatMap fun j => part k j d) ++ y) :
    (∀ j ∈ js, ∀ l ∈ stripe k j, l ∈ c ↔ l ∈ d) ∧ x = y := by
  induction js with
  | nil => simpa using eq
  | cons j js ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,List.append_assoc] at eq
    obtain ⟨here,tail⟩ := part_prefix eq
    obtain ⟨rest,last⟩ := ih tail
    refine ⟨?_,last⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact here
    · exact rest i mem

theorem token_prefix {k : Nat} (hk : 0 < k) {c d : Clause} {x y : Bits}
    (eq : token k c ++ x = token k d ++ y) :
    (∀ l, l ∈ c ↔ l ∈ d) ∧ x = y := by
  rw [token,token,List.append_assoc,List.append_assoc] at eq
  obtain ⟨e,tail⟩ := header_prefix eq
  rw [e] at tail
  obtain ⟨same,last⟩ := parts_prefix _ tail
  refine ⟨?_,last⟩
  intro l
  have member := (mem_stripe hk (l.index/k) l).mpr rfl
  have bound {z : Clause} (h : l ∈ z) : l.index/k < blocks k z :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (index_le h))
  constructor
  · intro h
    exact (same _ (List.mem_range.mpr (e ▸ bound h)) l member).mp h
  · intro h
    exact (same _ (List.mem_range.mpr (bound h)) l member).mpr h

end PvsNP.CutCapacity
