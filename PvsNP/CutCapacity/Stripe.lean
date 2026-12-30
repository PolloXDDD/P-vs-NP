import PvsNP.Sparse.Gaps

/-!
A counting bound for unary-index clauses. Group k consecutive
variable indices into one stripe of 2k signed literals. Stripe j
uses Rice parameter j. Its cost splits into a summable 2k / 2^j
term and a term paid by the actual unary indices.
-/
set_option autoImplicit false
namespace PvsNP.CutCapacity
open CNF Sparse

def row (k j : Nat) (b : Bool) : Clause :=
  (List.range k).map fun i => ⟨k*j+i,b⟩

def stripe (k j : Nat) := row k j false ++ row k j true

theorem stripe_length (k j : Nat) : (stripe k j).length = 2*k := by
  simp [stripe,row,Nat.two_mul]

theorem row_nodup (k j : Nat) (b : Bool) : (row k j b).Nodup := by
  apply Lookup.map_unique List.nodup_range
  intro i _ v _ eq
  simpa using eq

theorem stripe_nodup (k j : Nat) : (stripe k j).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨row_nodup ..,row_nodup ..,?_⟩
  intro l hl r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  simp

theorem mem_stripe {k : Nat} (hk : 0 < k) (j : Nat) (l : Literal) :
    l ∈ stripe k j ↔ l.index / k = j := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h <;>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h <;>
      simp only [Nat.mul_add_div hk,Nat.div_eq_of_lt (List.mem_range.mp hi),Nat.add_zero]
  · intro e
    subst j
    obtain ⟨i,b⟩ := l
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr
        ⟨i%k,List.mem_range.mpr (Nat.mod_lt i hk),by simp [Nat.div_add_mod]⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨i%k,List.mem_range.mpr (Nat.mod_lt i hk),by simp [Nat.div_add_mod]⟩)

def mask (k j : Nat) (c : Clause) : List Symbol :=
  (stripe k j).map fun l => if l ∈ c then some true else none

def part (k j : Nat) (c : Clause) := pack j (runs 0 (mask k j c))

theorem mask_length (k j : Nat) (c : Clause) : (mask k j c).length = 2*k := by
  rw [mask,List.length_map,stripe_length]

theorem part_prefix {k j : Nat} {c d : Clause} {x y : Bits}
    (e : part k j c ++ x = part k j d ++ y) :
    (∀ l ∈ stripe k j, l ∈ c ↔ l ∈ d) ∧ x = y := by
  obtain ⟨eq,rfl⟩ := pack_prefix e
  have same := runs_inj (by rw [mask_length,mask_length]) eq
  refine ⟨?_,rfl⟩
  intro l hl
  have val := List.map_eq_map_iff.mp same l hl
  by_cases a : l ∈ c <;> by_cases b : l ∈ d <;> simp_all

def bucket (k j : Nat) (c : Clause) := c.filter fun l => l.index / k == j

theorem part_count {k : Nat} (hk : 0 < k) (j : Nat) (c : Clause) :
    (runs 0 (mask k j c)).length ≤ (bucket k j c).length := by
  rw [runs_count,mask,List.filter_map,List.length_map]
  apply List.Nodup.length_le_of_subset ((stripe_nodup ..).filter _)
  intro l hl
  obtain ⟨mem,h⟩ := List.mem_filter.mp hl
  refine List.mem_filter.mpr ⟨?_,beq_iff_eq.mpr ((mem_stripe hk j l).mp mem)⟩
  by_cases hc : l ∈ c
  · exact hc
  · simp [hc] at h

theorem part_length {k : Nat} (hk : 0 < k) (j : Nat) (c : Clause) :
    (part k j c).length ≤ 1 + 2*k / 2^j + (if j = 0 then 6*k else 0)
      + 4 * (j * (bucket k j c).length) := by
  have b := encode_bound j (mask k j c)
  rw [mask_length] at b
  apply Nat.le_trans b
  cases j with
  | zero =>
    have upper := List.length_filter_le Option.isSome (mask k 0 c)
    rw [mask_length] at upper
    rw [runs_count]
    simp
    omega
  | succ j =>
    have cnt := part_count hk (j+1) c
    have le := Nat.mul_le_mul (by omega : j+1+3 ≤ 4*(j+1)) cnt
    rw [Nat.mul_assoc] at le
    simp only [Nat.succ_ne_zero,ite_false]
    omega

end PvsNP.CutCapacity
