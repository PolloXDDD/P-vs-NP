import PvsNP.TimeSpace.Many
import PvsNP.GraphDegree

/-!
Counting all finite controls in a growing state range, together with
every time and work budget capable of violating the tradeoff. This
estimate will permit a common lower bound witness for all of them.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF.DecisionDiagram Control

def stateCap (k : Nat) : Nat := 2^k / 128

def margin (k : Nat) : Nat := 32 * (k * stateCap k)

theorem cap_eq {k : Nat} (hk : 10 ≤ k) : stateCap k * 128 = 2^k :=
  Nat.div_mul_cancel (show 2^7 ∣ 2^k from Nat.pow_dvd_pow _ (by omega))

theorem cap_low {k : Nat} (hk : 10 ≤ k) : 8 ≤ stateCap k := by
  have := cap_eq hk
  have h : 1024 ≤ 2^k := Nat.pow_le_pow_right (n := 2) (by decide) hk
  omega

theorem margin_eq {k : Nat} (hk : 10 ≤ k) : 4 * margin k = payload k := by
  unfold margin payload
  rw [←cap_eq hk,show 128 = 4*32 by decide]
  ac_rfl

theorem exact_population {k q : Nat} (hk : 10 ≤ k) (hq : q ≤ stateCap k) :
    (exactSize q).length ≤ 2^k * (2^k)^(27*stateCap k) := by
  have := cap_eq hk
  have := cap_low hk
  rw [exactSize_length]
  apply Nat.mul_le_mul (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_left (show 2 + q*81 ≤ 2^k by omega) _)
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))

theorem pool_bound {k : Nat} (hk : 10 ≤ k) :
    (pool (stateCap k)).length ≤ 2^(k + k*(27*stateCap k) + k) := by
  have len : (List.range (stateCap k+1)).length ≤ 2^k := by
    rw [List.length_range]
    have := cap_eq hk
    have := cap_low hk
    omega
  have h := flatMap_count exactSize (List.range (stateCap k+1)) _
    (fun q hq => exact_population hk (Nat.le_of_lt_succ (List.mem_range.mp hq)))
  exact Nat.le_trans h (by
    rw [Nat.pow_add,Nat.pow_add, Nat.pow_mul 2 k (27*stateCap k)]
    exact Nat.mul_le_mul_left _ len)

structure Budget where
  machine : Machine
  time : Nat
  store : Nat

def population (n k : Nat) : List Budget :=
  (pool (stateCap k)).flatMap fun m =>
    (List.range (n*n)).flatMap fun t => (List.range (n*n)).map fun s => ⟨m,t,s⟩

theorem population_length (n k : Nat) :
    (population n k).length = (pool (stateCap k)).length * (n*n*(n*n)) := by
  rw [population]
  refine (length_flat (n := n*n*(n*n)) ?_)
  intro m
  rw [length_flat (n := n*n) (by intro; simp),List.length_range]

theorem length_exp {k n : Nat} (scale : Scale n k) : n ≤ 2^(3*k+8) := by
  have kpow : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
  have upper := scale.bounds.2.1
  rw [volume_eq] at upper
  have h := Nat.le_trans upper (Nat.mul_le_mul (show 192 ≤ 2^8 by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul kpow kpow)))
  rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at h
  rwa [show 3*k+8 = 8+(k+k+k) by omega]

/-- At least a quarter of the payload remains in reserve after
    accounting for every control and every pair of budgets. -/
theorem population_bound {k n : Nat} (scale : Scale n k) :
    (population n k).length ≤ 2^(margin k) := by
  have h := length_exp scale
  have sq := Nat.mul_le_mul h h
  rw [population_length]
  apply Nat.le_trans (Nat.mul_le_mul (pool_bound scale.large) (Nat.mul_le_mul sq sq))
  simp only [←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hk := scale.large
  have enough := Nat.mul_le_mul_left k (cap_low hk)
  rw [Nat.mul_comm k 8] at enough
  unfold margin
  rw [Nat.mul_left_comm k 27]
  omega

theorem Scale.log_pos {k n : Nat} (scale : Scale n k) : 0 < n.log2 :=
  Nat.lt_of_lt_of_le (by have := scale.large; omega) scale.bounds.1

theorem in_population {k n T s : Nat} (scale : Scale n k) (m : Machine)
    (cap : m.q ≤ stateCap k) (pos : 0 < T)
    (small : 512 * (T * message m.q s) * n.log2 < n*n) :
    Budget.mk m T s ∈ population n k := by
  have a := Nat.mul_le_mul_left (512 * (T * message m.q s)) scale.log_pos
  have b := Nat.mul_le_mul_left T (show 1 ≤ message m.q s by unfold message; omega)
  have c := Nat.mul_le_mul_right (message m.q s) pos
  have d : s ≤ message m.q s := by unfold message; omega
  exact List.mem_flatMap.mpr ⟨m,(mem_pool _ _).mpr cap,
    List.mem_flatMap.mpr ⟨T,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),rfl⟩⟩⟩

theorem two_margins_lost {k n T s : Nat} (scale : Scale n k) (m : Machine)
    (small : 512 * (T * message m.q s) * n.log2 < n*n) :
    message m.q s * (T / middle k n) + 2*margin k ≤ payload k := by
  have bound : 2 * (message m.q s * (T / middle k n)) < payload k := by
    apply Nat.lt_of_not_ge
    intro h
    have est : payload k * middle k n ≤ 2 * (T * message m.q s) := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ h)
      rw [Nat.mul_assoc 2,Nat.mul_assoc,Nat.mul_comm (message m.q s)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self T _))
    have too := Nat.le_trans scale.square
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ est))
    rw [←Nat.mul_assoc 256 2] at too
    exact Nat.not_le_of_lt small too
  have := margin_eq scale.large
  omega

end PvsNP.TimeSpace
