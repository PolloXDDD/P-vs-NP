import PvsNP.TimeSpace.Selectors
import PvsNP.ParityExtension

/-!
All estimates use the actual unary-return CNF bit encoding. Each of
the 2^k rows has 2k literals on fewer than 3k lower indices, so the k
payload bits cost O(k²) bits in the word. The selector constraints
cost O(k³) bits only once.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF CNFBound Clauses Lookup

def payload (k : Nat) := k * 2^k
def volume (k : Nat) := payload k * k
def chunk (k : Nat) := 16 * volume k

theorem volume_eq (k : Nat) : volume k = k*k*2^k := by
  unfold volume payload
  ac_rfl

theorem volume_low (k : Nat) (hk : 10 ≤ k) :
    2^k ≤ volume k ∧ 104 ≤ volume k := by
  have power := fast_growth k hk
  have h := Nat.mul_le_mul_right (2^k) (show 1 ≤ k*k by
    have := Nat.mul_le_mul hk hk
    omega)
  rw [Nat.one_mul,←volume_eq] at h
  omega

theorem formula_bound {f : Formula} {w k : Nat} (width : ∀ c ∈ f, c.length ≤ w)
    (vars : ∀ c ∈ f, ∀ l ∈ c, l.index ≤ 3*k) :
    (formulaCode f).length ≤ ((6*k+4)*w+1)*f.length := by
  have idx : ∀ l ∈ f.flatten, l.index ≤ 3*k := by
    intro l hl
    obtain ⟨c,hc,h⟩ := List.mem_flatten.mp hl
    exact vars c hc l h
  have h := formula_length_le f (3*k) idx
  have num := ParityProjection.width_literal_bound f w width
  have upper := Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left _ num) _)
  rwa [show 2*(3*k) = 6*k by omega,←Nat.mul_assoc,←Nat.succ_mul] at upper

theorem pattern_len (w : Bits) : (pattern w).length = w.length := by
  induction w <;> simp_all [pattern]

theorem half_size {k : Nat} {xs : Table} (hx : xs ∈ family k)
    (flip : Bool) : (formulaCode (half k flip xs)).length ≤ ((6*k+4)*(2*k)+1)*2^k := by
  have num : (half k flip xs).length = 2^k := by
    rw [half,Control.length_flat (n := 1) (by intro; rfl),Nat.mul_one]
    simp [records,vectors_length,(table_shape hx).1]
  rw [←num]
  apply formula_bound
  · intro c hc
    obtain ⟨⟨key,w⟩,mem,hc⟩ := List.mem_flatMap.mp hc
    obtain rfl := List.mem_singleton.mp hc
    simp [misses,pattern_len,(record_shape hx mem).1,Nat.two_mul]
  · intro c hc l hl
    obtain ⟨⟨key,w⟩,mem,hc⟩ := List.mem_flatMap.mp hc
    obtain rfl := List.mem_singleton.mp hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    change p.index ≤ 3*k
    rcases List.mem_append.mp hp with h | h
    · have e := (pattern_read key p h).1
      have len := (record_shape hx mem).1
      omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact Nat.le_of_lt (selector_range (List.mem_range.mp hi) _).2

theorem exclusive_size (k : Nat) :
    (formulaCode (exclusive k)).length ≤ ((6*k+4)*2+1)*(2*k*(2*k)) := by
  have num : (exclusive k).length = 2*k*(2*k) := by
    have line (i : Nat) : ((gates k).flatMap (banPair i)).length = 2*k := by
      rw [Control.length_flat (n := 1) (by intro; rfl)]
      simp [gates]
    rw [exclusive,Control.length_flat line]
    simp [gates]
  rw [←num]
  apply formula_bound
  · intro c hc
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp mem
    obtain rfl := List.mem_singleton.mp hc
    exact Nat.le_refl _
  · intro c hc l hl
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp mem
    obtain rfl := List.mem_singleton.mp hc
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact Nat.le_of_lt (mem_gates.mp hi).2
    · exact Nat.le_of_lt (mem_gates.mp hj).2

theorem half_room {k : Nat} {xs : Table} (hk : 10 ≤ k) (hx : xs ∈ family k) (flip : Bool) :
    (formulaCode (half k flip xs)).length + 104 ≤ chunk k := by
  have sq := Nat.mul_le_mul_right k hk
  have cost : ((6*k+4)*(2*k)+1) ≤ 13*(k*k) := by
    rw [Nat.add_mul,Nat.mul_mul_mul_comm 6 k 2 k]
    omega
  have b := Nat.le_trans (half_size hx flip) (Nat.mul_le_mul_right (2^k) cost)
  rw [Nat.mul_assoc,← volume_eq] at b
  have := (volume_low k hk).2
  unfold chunk
  omega

theorem exclusive_room (k : Nat) (hk : 10 ≤ k) :
    (formulaCode (exclusive k)).length + 104 ≤ chunk k := by
  have e : ((6*k+4)*2+1)*(2*k*(2*k)) = (48*k+36)*(k*k) := by
    rw [Nat.mul_mul_mul_comm 2 k 2 k,←Nat.mul_assoc]
    congr 1
    omega
  have h := exclusive_size k
  rw [e] at h
  have cost := Nat.mul_le_mul_right (k*k)
    (show 48*k+36 ≤ 2^k by have := fast_growth k hk; omega)
  rw [Nat.mul_comm (2^k),←volume_eq] at cost
  have := (volume_low k hk).2
  unfold chunk
  omega

end PvsNP.TimeSpace
