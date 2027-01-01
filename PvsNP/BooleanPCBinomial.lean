import PvsNP.BooleanPCSampleExistence

/-! A sharper combinatorial estimate for the number of masks
of exactly k true coordinates. All bounds are cross-multiplied
natural-number inequalities. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open FiniteSampling
open Degree
open ParityProjection (words)
open Affine.Union (binom binom_zero)

theorem weight_masks_zero (n : Nat) : (weightMasks n 0).length=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [weightMasks,words,List.filter_append,List.filter_map,Function.comp_def,weight] at ih ⊢
    have e : (fun x : Bits => 1+weight x==0)=(fun _ => false) := by
      funext x
      apply Bool.eq_false_iff.mpr
      intro h
      have a := beq_iff_eq.mp h
      omega
    have empty : ((words n).filter fun _ => false)=[] := List.filter_eq_nil_iff.mpr (by simp)
    rw [e,empty,List.length_nil,Nat.add_zero]
    exact ih

theorem weight_masks_pascal (n k : Nat) :
    (weightMasks (n+1) (k+1)).length=
      (weightMasks n k).length+(weightMasks n (k+1)).length := by
  simp [weightMasks,words,List.filter_append,List.filter_map,Function.comp_def,weight]
  have e : (fun x : Bits => 1+weight x==k+1)=(fun x => weight x==k) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  rw [e,Nat.add_comm]

theorem weight_masks_binom (n k : Nat) : (weightMasks n k).length=binom n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rw [weight_masks_zero,binom]
    | succ k => rw [weight_masks_pascal,ih,ih,binom]

theorem factorial_pos (k : Nat) : 0<factorial k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (by omega) ih

/-- The first two terms of the binomial expansion are already
bounded by the full power, proved without the binomial theorem. -/
theorem power_first_two (n k : Nat) :
    n^(k+1)+(k+1)*n^k≤(n+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := Nat.mul_le_mul_right (n+1) ih
    rw [←Nat.pow_succ _ (k+1)] at e
    calc
      _ ≤ (n^(k+1)+(k+1)*n^k)*(n+1) := by
        have eq : (n^(k+1)+(k+1)*n^k)*(n+1)=
            n^(k+1+1)+(k+1+1)*n^(k+1)+(k+1)*n^k := by
          rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc (k+1) (n^k) n,←Nat.pow_succ n k,
            ←Nat.pow_succ n (k+1),Nat.add_mul (k+1) 1 (n^(k+1)),Nat.one_mul]
          simp only [Nat.succ_eq_add_one]
          omega
        rw [eq]
        omega
      _ ≤ _ := e

theorem factorial_binom_bound (n k : Nat) : factorial k*binom n k≤n^k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [factorial,binom]
  | succ n ih =>
    cases k with
    | zero => simp [factorial,binom]
    | succ k =>
      rw [binom,Nat.mul_add]
      have a : factorial (k+1)*binom n k≤(k+1)*n^k := by
        rw [factorial,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (ih k)
      have b := ih (k+1)
      exact Nat.le_trans (Nat.add_le_add a b)
        (by rw [Nat.add_comm]; exact power_first_two n k)

theorem factorial_twos (k : Nat) (kp : 0<k) : 2^(k-1)≤factorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      rw [factorial]
      have le := ih (by omega)
      have e := Nat.mul_le_mul (by omega : 2≤k+1+1) le
      rw [show k+1+1-1=k+1 by omega,Nat.pow_succ]
      simpa [Nat.mul_comm] using e

/-- Binomial expansion with the unit added to an arbitrary
natural base. -/
theorem binomial_one_add (n a : Nat) :
    ((List.range (n+1)).map fun j => binom n j*a^(n-j)).sum=(a+1)^n := by
  induction n with
  | zero => simp [binom]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [binom, Nat.sub_zero,Nat.one_mul,Function.comp_def,Nat.succ_sub_succ_eq_sub]
    have eq : ((List.range (n+1)).map fun j => (binom n j+binom n (j+1))*a^(n-j))=
      (List.range (n+1)).map (fun j => binom n j*a^(n-j)+binom n (j+1)*a^(n-j)) := by
      apply List.map_congr_left
      intro j _
      exact Nat.add_mul _ _ _
    rw [eq,FiniteSampling.sum_add,ih]
    have tail : ((List.range (n+1)).map fun j => binom n (j+1)*a^(n-j)).sum+ a^ (n+1)=a*(a+1)^n := by
      have same : ((List.range (n+1)).map fun j => binom n (j+1)*a^(n-j)).sum=
          ((List.range n).map fun j => binom n (j+1)*a^(n-j)).sum := by
        rw [List.range_succ,List.map_append,List.sum_append]
        simp [binom_zero (by omega : n<n+1)]
      rw [same]
      have e : a*((List.range (n+1)).map fun j => binom n j*a^(n-j)).sum=
          a^(n+1)+((List.range n).map fun j => binom n (j+1)*a^(n-j)).sum := by
        rw [sum_scale,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
        simp only [binom,Nat.sub_zero,Nat.one_mul,Function.comp_def]
        have em : ((List.range n).map fun j => a*(binom n (j+1)*a^(n-(j+1))))=
            (List.range n).map (fun j => binom n (j+1)*a^(n-j)) := by
          apply List.map_congr_left
          intro j hj
          have lt := List.mem_range.mp hj
          rw [show n-j=(n-(j+1))+1 by omega,Nat.pow_succ]
          ac_rfl
        rw [em,Nat.pow_succ]
        ac_rfl
      rw [ih] at e
      omega
    rw [Nat.pow_succ (a+1) n,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_comm ((a+1)^n) a]
    omega

/-- A geometric sum in reverse order; the inequality is enough
for the factorial estimate. -/
theorem reverse_two_sum (n : Nat) :
    ((List.range n).map fun j => 2^(n-j)).sum≤2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Nat.sub_zero,Function.comp_def,Nat.succ_sub_succ_eq_sub]
    rw [Nat.pow_succ 2 (n+1)]
    omega

theorem power_one_more_bound (k : Nat) :
    (k+1)^k≤3*k^k := by
  cases k with
  | zero => decide
  | succ k =>
    let n := k+1
    change (n+1)^n≤3*n^n
    have np : 0<n := by omega
    have step : ∀ j∈List.range n,
        2^n*(binom n (j+1)*n^(n-(j+1)))≤2^(n-j)*n^n := by
      intro j hj
      have jl := List.mem_range.mp hj
      have f := factorial_binom_bound n (j+1)
      have tw := factorial_twos (j+1) (by omega)
      have a : 2^j*binom n (j+1)≤n^(j+1) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by simpa using tw)) f
      have b : 2^j*binom n (j+1)*n^(n-(j+1))≤n^n := by
        calc
          _ ≤ n^(j+1)*n^(n-(j+1)) := Nat.mul_le_mul_right _ a
          _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)]
      have c := Nat.mul_le_mul_left (2^(n-j)) b
      have eq : 2^(n-j)*(2^j*binom n (j+1)*n^(n-(j+1)))=
          2^n*(binom n (j+1)*n^(n-(j+1))) := by
        rw [show 2^n=2^(n-j)*2^j by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]]
        ac_rfl
      rwa [eq] at c
    have b : 2^n*((List.range n).map fun j => binom n (j+1)*n^(n-(j+1))).sum≤2^(n+1)*n^n := by
      rw [sum_scale]
      have a := sum_le_sum (List.range n)
        (fun j => 2^n*(binom n (j+1)*n^(n-(j+1))))
        (fun j => 2^(n-j)*n^n) step
      have eq : ((List.range n).map fun j => 2^(n-j)*n^n).sum=
          n^n*((List.range n).map fun j => 2^(n-j)).sum := by
        rw [sum_scale]
        congr 1
        apply List.map_congr_left
        intro j _
        exact Nat.mul_comm _ _
      rw [eq] at a
      exact Nat.le_trans a (by rw [Nat.mul_comm (2^(n+1)) (n^n)]; exact Nat.mul_le_mul_left _ (reverse_two_sum n))
    have exp := binomial_one_add n n
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map] at exp
    simp only [binom,Nat.sub_zero,Nat.one_mul,Function.comp_def] at exp
    apply Nat.le_of_mul_le_mul_left (c := 2^n) _ (Nat.pow_pos (by decide))
    rw [←exp,Nat.mul_add]
    rw [Nat.pow_succ 2 n] at b
    calc
      _ ≤ 2^n*n^n+2^n*2*n^n := Nat.add_le_add_left b _
      _ = _ := by rw [show 3=1+2 by decide,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_assoc]

theorem factorial_power_bound (k : Nat) : k^k≤3^k*factorial k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have a := Nat.le_trans (power_one_more_bound k) (Nat.mul_le_mul_left 3 ih)
    rw [Nat.pow_succ (k+1) k,factorial,Nat.pow_succ 3 k]
    calc
      _ ≤ (3*(3^k*factorial k))*(k+1) := Nat.mul_le_mul_right _ a
      _ = _ := by ac_rfl

theorem weight_masks_entropy (n k : Nat) :
    (weightMasks n k).length*k^k≤(4*n)^k := by
  rw [weight_masks_binom]
  calc
    _ ≤ binom n k*(3^k*factorial k) := Nat.mul_le_mul_left _ (factorial_power_bound k)
    _ = 3^k*(factorial k*binom n k) := by ac_rfl
    _ ≤ 3^k*n^k := Nat.mul_le_mul_left _ (factorial_binom_bound n k)
    _ = (3*n)^k := (Nat.mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by omega) k

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
