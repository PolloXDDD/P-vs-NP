import PvsNP.Sparse.Lower

/-!
Linear-time specialization. For fixed C and q the Rice parameter
is O(log log n), giving simultaneous occupancy Ω(n/(log n log log n))
at arrivals on more than half the middle boundaries.
-/
set_option autoImplicit false
namespace PvsNP.Sparse
open TimeSpace Trimmed CNF

def factor (C n : Nat) := 4096*C*n.log2
def width (C n : Nat) := (factor C n * (5*C)).log2 + 1
def quota (C n : Nat) := n / (factor C n * (width C n + 3))

/-- Sufficient size for the overhead of the state and the width.
    This threshold need not be sharp. -/
def start (q C : Nat) := max (outset q) (outset (8 * (C * (q.log2 + 5 + 5*C))))

theorem enough {n k C q : Nat} (scale : Scale n k) (late : start q C ≤ n) :
    factor C n * ((q.log2 + 5 + 5*C) * n.log2) ≤ n := by
  let B := C * (q.log2 + 5 + 5*C)
  have fits : 8*B ≤ stateCap k := scale.fixed_control (Nat.le_trans (Nat.le_max_right ..) late)
  have exp : 8*B*128 ≤ 2^k := by
    rw [←cap_eq scale.large]
    exact Nat.mul_le_mul_right _ fits
  have np : n ≠ 0 := by have := scale.log_pos; intro e; subst n; contradiction
  have log : n.log2 ≤ 4*k := by
    have lt := (Nat.log2_lt np).mpr (Nat.lt_of_le_of_lt (length_exp scale)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by have := scale.large; omega : 3*k+8 < 4*k+1)))
    omega
  calc
    _ = 4096 * B * (n.log2 * n.log2) := by unfold factor B; ac_rfl
    _ ≤ 4096 * B * (4*k * (4*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul log log)
    _ = 64 * (k*k) * (8*B*128) := by
      rw [Nat.mul_mul_mul_comm 4 k 4 k,←Nat.mul_assoc,show 4*4 = 16 by decide,
        Nat.mul_right_comm 4096 B 16,Nat.mul_assoc 8 B 128,Nat.mul_comm B 128,
        ←Nat.mul_assoc 8 128,show 4096*16 = 64*(8*128) by decide]
      ac_rfl
    _ ≤ 64 * (k*k) * 2^k := Nat.mul_le_mul_left _ exp
    _ = 4 * chunk k := by
      rw [chunk,volume_eq,show 64 = 4*16 by decide]
      ac_rfl
    _ ≤ n := scale.lo

theorem width_bound {n C q : Nat} (cl : 0 < C) (log : 0 < n.log2)
    (room : factor C n * ((q.log2 + 5 + 5*C) * n.log2) ≤ n) :
    width C n ≤ n.log2 + 1 := by
  have hi := Nat.le_mul_of_pos_right (q.log2 + 5 + 5*C) log
  have le : factor C n * (5*C) ≤ n :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) room
  have pos : 0 < factor C n * (5*C) := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) cl) log) (by omega)
  unfold width
  exact Nat.succ_le_succ ((Nat.le_log2 (by omega : n ≠ 0)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) le))

theorem distance_cost {n C t : Nat} (cl : 0 < C) (np : 0 < n) (fast : t ≤ C*n) :
    factor C n * ((2*(2*t)+1)/2^width C n) ≤ n := by
  have d := Nat.lt_log2_self (n := factor C n * (5*C))
  have le := Nat.mul_le_mul_left ((2*(2*t)+1)/2^width C n) (Nat.le_of_lt d)
  have b := Nat.le_trans le (Nat.div_mul_le_self (2*(2*t)+1) (2^width C n))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 5*C)
  rw [Nat.mul_left_comm,←Nat.mul_assoc (factor C n),Nat.mul_comm (factor C n * (5*C)),
    Nat.mul_assoc 5 C n]
  have := Nat.mul_pos cl np
  omega

theorem linear_price {q C n k t : Nat} (cl : 0 < C) (scale : Scale n k)
    (late : start q C ≤ n) (fast : t ≤ C*n) :
    1024 * (price q (width C n) (2*t) (quota C n) * t) * n.log2 < n*n := by
  have log := scale.log_pos
  have np : 0 < n := Nat.lt_of_lt_of_le log (Nat.log2_le_self _)
  have room := enough scale late
  have h := width_bound cl log room
  have base : factor C n * (q.log2 + 3 + width C n) ≤ n := by
    apply Nat.le_trans _ room
    apply Nat.mul_le_mul_left
    have := Nat.le_mul_of_pos_right (q.log2 + 4 + 5*C) log
    rw [show q.log2 + 5 + 5*C = (q.log2 + 4 + 5*C)+1 by omega,Nat.succ_mul]
    omega
  have cells : factor C n * ((width C n + 3) * quota C n) ≤ n := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have dist := distance_cost cl np fast
  let P := price q (width C n) (2*t) (quota C n)
  have budget : factor C n * P ≤ 3*n := by
    unfold P price
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have strict : 1024*C*n.log2 * P < n := by
    rw [factor,show 4096 = 4*1024 by decide,Nat.mul_assoc 4,Nat.mul_assoc 4,Nat.mul_assoc 4] at budget
    omega
  calc
    _ ≤ 1024 * (P * (C*n)) * n.log2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fast))
    _ = 1024*C*n.log2 * P * n := by ac_rfl
    _ < n*n := Nat.mul_lt_mul_of_pos_right strict np

/-- A time bound for this run alone forces many simultaneous
    nonblank symbols at a majority of distinct middle boundaries. -/
theorem linear_busy (m : Machine) (p : Bound) (dec : Decides m p LanguageOfCNF)
    {C n : Nat} (cl : 0 < C) (late : start m.q C ≤ n) :
    let a := sample (Nat.le_trans (threshold_le m.q) (Nat.le_trans (Nat.le_max_left ..) late))
    a.input.length = n ∧ ¬ Satisfiable a.formula ∧
    ∀ t, (∃ b, m.eval a.input [] t = some b) → t ≤ C*n →
      middle a.k n < 2 * (busy a m t (quota C n)).length ∧
      n/4 < (busy a m t (quota C n)).length := by
  have delay : outset m.q ≤ n := Nat.le_trans (Nat.le_max_left ..) late
  let a := sample (Nat.le_trans (threshold_le _) delay)
  obtain ⟨len,no,law⟩ := eventually_busy m p dec delay
  exact ⟨len,no,fun t run fast => law t run _ _ (linear_price cl a.scale late fast)⟩

end PvsNP.Sparse
