import PvsNP.CNFBound.Padding

/-! Quantitative estimates for choosing a hard family at an exact length. -/
set_option autoImplicit false
namespace PvsNP.CNFBound

theorem size_lower (k : Nat) : 2^k ≤ size k := by
  have h : 1 ≤ block (2*k) := by unfold block; omega
  have big := Nat.mul_le_mul_left (2^k) h
  rw [Nat.mul_one] at big
  exact Nat.le_trans big (Nat.le_add_right _ _)

theorem cutoff (k₀ n : Nat) (big : size k₀+104 ≤ n) :
    ∃ k, k₀ ≤ k ∧ size k+104 ≤ n ∧ n < size (k+1)+104 := by
  apply Classical.byContradiction
  intro none
  have all (k : Nat) (hk : k₀ ≤ k) : size k+104 ≤ n := by
    induction hk with
    | refl => exact big
    | @step i hi ih =>
      exact Nat.le_of_not_gt fun bad => none ⟨i,hi,ih,bad⟩
  have limit := all (k₀+n) (Nat.le_add_right _ _)
  have low := size_lower (k₀+n)
  have high := Nat.lt_two_pow_self (n:=k₀+n)
  omega

theorem next_block (k : Nat) (hk : 10 ≤ k) :
    block (2*(k+1)) ≤ 6*(k*k) ∧ querySize (2*(k+1))+104 ≤ 8*(k*k) := by
  have sq := Nat.mul_le_mul_right k hk
  unfold block querySize
  rw [Nat.mul_mul_mul_comm 2 (k+1) 2 (k+1)]
  rw [Nat.succ_mul k (k+1),Nat.mul_succ k k]
  omega

/-- The next family is close enough that padding loses only a constant. -/
theorem size_upper (k : Nat) (hk : 10 ≤ k) :
    size (k+1)+104 ≤ (k*2^k)*(16*k) := by
  obtain ⟨bb,bq⟩ := next_block k hk
  have two : 2 ≤ 2^k := Nat.le_trans (by decide : 2 ≤ 2^10)
    (Nat.pow_le_pow_right (by decide) hk)
  have extra : 8*(k*k) ≤ 4*(k*k)*2^k := by
    have e := Nat.mul_le_mul_left (4*(k*k)) two
    omega
  unfold size startSize
  rw [Nat.pow_succ,Nat.add_assoc]
  calc
    _ ≤ 2^k*2*(6*(k*k)) + 4*(k*k)*2^k :=
      Nat.add_le_add (Nat.mul_le_mul_left _ bb) (Nat.le_trans bq extra)
    _ = 12*(k*k*2^k) + 4*(k*k*2^k) := by
      rw [show 12 = 2*6 by decide]
      ac_rfl
    _ = (k*2^k)*(16*k) := by rw [← Nat.add_mul,show 12+4=16 by decide]; ac_rfl

theorem position_estimate {k n : Nat} (hn : n ≤ (k*2^k)*(16*k)) :
    2*n+1 ≤ 2^(3*k+6) := by
  have e : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
  have b := Nat.le_trans hn (Nat.mul_le_mul (Nat.mul_le_mul_right (2^k) e) (Nat.mul_le_mul_left 16 e))
  have eq : (2^k*2^k)*(16*2^k) = 16*2^(3*k) := by
    rw [show 3*k=k+k+k by omega,Nat.pow_add,Nat.pow_add]; ac_rfl
  rw [eq] at b
  have pos := Nat.one_le_pow (3*k) 2 (by decide)
  rw [Nat.pow_add]
  omega

def extra (k : Nat) := k*2^k/16

def overhead (n : Nat) := n / (256 * n.log2)

theorem overhead_le {k n : Nat} (hk : 10 ≤ k) (lo : size k ≤ n)
    (hi : n ≤ (k*2^k)*(16*k)) : overhead n ≤ extra k := by
  have pow := Nat.le_trans (size_lower k) lo
  have pos := Nat.one_le_pow k 2 (by decide)
  have log := (Nat.le_log2 (by omega : n ≠ 0)).mpr pow
  have e : n / (16*k) ≤ k*2^k :=
    (Nat.div_le_iff_le_mul (by omega : 0 < 16*k)).mpr (by omega)
  unfold overhead extra
  apply Nat.le_trans _ (Nat.div_le_div_right e)
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_left (by omega) (by omega)

theorem fast_growth (k : Nat) (hk : 10 ≤ k) : 64*k+170 < 2^k := by
  induction hk with
  | refl => decide
  | @step k hk ih => rw [Nat.pow_succ]; omega

theorem gap (k : Nat) (hk : 10 ≤ k) :
    4*k + 8*(querySize (2*k)+extra k) + 11 < k*2^k := by
  have h := Nat.mul_lt_mul_of_pos_left (fast_growth k hk) (by omega : 0 < k)
  rw [Nat.mul_add k (64*k) 170,show k*(64*k) = 64*(k*k) by ac_rfl] at h
  unfold querySize extra
  rw [Nat.mul_mul_mul_comm 2 k 2 k]
  omega

end PvsNP.CNFBound
