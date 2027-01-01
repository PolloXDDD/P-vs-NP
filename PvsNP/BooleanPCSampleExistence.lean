import PvsNP.BooleanPCBadSample
import PvsNP.BooleanPCExpansionBarrier

/-! An explicit, deliberately coarse finite counting proof:
for every requested expansion radius r there exists an
unsatisfiable width-three CNF with boundary expansion 1/2
up to r. The construction takes n=B^4, with B polynomial
in r. It proves unbounded degree at width three, not the
linear-in-n degree bound of sharper random-CNF analyses. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open FiniteSampling
open Degree

def groupLimit (r : Nat) : Nat := (r+1)*(2*r+1)
def sampleScale (r : Nat) : Nat := 4*groupLimit r

theorem group_limit_pos (r : Nat) : 0<groupLimit r :=
  Nat.mul_pos (by omega) (by omega)

theorem sample_scale_pos (r : Nat) : 0<sampleScale r :=
  Nat.mul_pos (by decide) (group_limit_pos r)

theorem sum_scale {α : Type} (xs : List α) (g : α → Nat) (L : Nat) :
    L*(xs.map g).sum=(xs.map fun x => L*g x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]

theorem group_count_scaled {r k h B : Nat}
    (kp : 0<k) (kr : k≤r) (hr : 4*h<7*k)
    (Bp : 0<B) (Br : r≤B) (large : sampleScale r*(28*(2*r)^3)≤B) :
    sampleScale r*groupContribution (B^4) (6*(B^4)) k h≤
      (8*(B^4)^3)^(6*(B^4)) := by
  let n := B^4
  let m := 6*n
  let L := sampleScale r
  let T := 8*n^3
  change L*groupContribution n m k h≤T^m
  have np : 0<n := Nat.pow_pos Bp
  have Bn : B≤n := Nat.le_pow (by decide)
  have km : k≤m := by unfold m; omega
  have hk : h≤2*k := by omega
  have hR : h≤2*r := by omega
  have a : (weightMasks m k).length≤(7*n)^k :=
    Nat.le_trans (weight_mask_count m k) (Nat.pow_le_pow_left (by unfold m; omega) k)
  have b : (weightMasks n h).length≤(2*n)^h :=
    Nat.le_trans (weight_mask_count n h) (Nat.pow_le_pow_left (by omega) h)
  have ab : (weightMasks m k).length*(weightMasks n h).length*(8*h^3)^k≤
      (7*n)^k*(2*n)^h*(8*h^3)^k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul a b)
  have two : 2^h≤4^k := by
    have e := Nat.pow_le_pow_right (by decide : 0<2) hk
    rw [Nat.pow_mul] at e
    exact e
  have const : (7*n)^k*(2*n)^h*(8*h^3)^k≤
      8^k*(28*h^3)^k*n^(k+h) := by
    rw [Nat.mul_pow 7 n k,Nat.mul_pow 2 n h,Nat.mul_pow 8 (h^3) k,
      Nat.mul_pow 28 (h^3) k,Nat.pow_add]
    calc
      _ = (7^k*2^h)*(8^k*(h^3)^k*(n^k*n^h)) := by ac_rfl
      _ ≤ (7^k*4^k)*(8^k*(h^3)^k*(n^k*n^h)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ two)
      _ = _ := by rw [←Nat.mul_pow]; ac_rfl
  have lp : 0<L := sample_scale_pos r
  have lpow : L≤L^k := Nat.le_pow kp
  have lbase : L*(28*h^3)≤B :=
    Nat.le_trans (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left hR 3))) large
  have lconst : L*(28*h^3)^k≤B^k := by
    calc
      _ ≤ L^k*(28*h^3)^k := Nat.mul_le_mul_right _ lpow
      _ = (L*(28*h^3))^k := (Nat.mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left lbase k
  have exp : B^k*n^(k+h)≤n^(3*k) := by
    unfold n
    rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul]
    exact Nat.pow_le_pow_right Bp (by omega)
  have core : L*((weightMasks m k).length*(weightMasks n h).length*(8*h^3)^k)≤T^k := by
    calc
      _ ≤ L*((7*n)^k*(2*n)^h*(8*h^3)^k) := Nat.mul_le_mul_left _ ab
      _ ≤ L*(8^k*(28*h^3)^k*n^(k+h)) := Nat.mul_le_mul_left _ const
      _ = 8^k*((L*(28*h^3)^k)*n^(k+h)) := by ac_rfl
      _ ≤ 8^k*(B^k*n^(k+h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lconst)
      _ ≤ 8^k*n^(3*k) := Nat.mul_le_mul_left _ exp
      _ = T^k := by unfold T; rw [Nat.mul_pow, Nat.pow_mul]
  unfold groupContribution
  change L*((weightMasks m k).length*(weightMasks n h).length*(8*h^3)^k*T^(m-k))≤_
  rw [←Nat.mul_assoc]
  calc
    _ ≤ T^k*T^(m-k) := Nat.mul_le_mul_right _ core
    _ = T^m := by rw [←Nat.pow_add,Nat.add_sub_of_le km]

theorem bad_bound_quarter {r B : Nat} (Bp : 0<B) (Br : r≤B)
    (large : sampleScale r*(28*(2*r)^3)≤B) :
    4*badBound (B^4) (6*(B^4)) r≤(8*(B^4)^3)^(6*(B^4)) := by
  let n := B^4
  let m := 6*n
  let T := (8*n^3)^m
  let G := groupLimit r
  let L := sampleScale r
  change 4*badBound n m r≤T
  have a : L*badBound n m r≤(badGroups r).length*T := by
    rw [bad_bound_grouped,sum_scale,←sum_const (badGroups r) T]
    apply sum_le_sum
    intro g gm
    obtain ⟨kp,kr,hr⟩ := group_mem.mp gm
    exact group_count_scaled kp kr hr Bp Br large
  have b : (badGroups r).length≤G := bad_groups_length r
  have c : L*badBound n m r≤G*T := Nat.le_trans a (Nat.mul_le_mul_right _ b)
  have e : L*badBound n m r=G*(4*badBound n m r) := by unfold L sampleScale G; ac_rfl
  rw [e] at c
  exact Nat.le_of_mul_le_mul_left c (group_limit_pos r)

/-- The satisfiable fraction at density six is at most one half
for n≥7, using integer powers only. -/
theorem sat_bound_half {n : Nat} (seven : 7≤n) :
    2*(2^n*(7*n^3)^(6*n))≤(8*n^3)^(6*n) := by
  have p : 2*235298^n≤262144^n := by
    obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le seven
    rw [eq,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) t)
  have eq1 : 2^n*(7*n^3)^(6*n)=235298^n*(n^3)^(6*n) := by
    rw [Nat.mul_pow,Nat.pow_mul 7 6 n,←Nat.mul_assoc,←Nat.mul_pow]
  have eq2 : (8*n^3)^(6*n)=262144^n*(n^3)^(6*n) := by
    rw [Nat.mul_pow,Nat.pow_mul 8 6 n]
  rw [eq1,eq2,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ p

def sampleBase (r : Nat) : Nat := 7+r+sampleScale r*(28*(2*r)^3)

/-- Every finite radius is attained by a bounded, unsatisfiable
width-three instance in the uniform tuple space. -/
theorem expanding_unsat_at_sample_size (r : Nat) :
    ∃ f,BooleanPolynomial.Bounded ((sampleBase r)^4) f ∧ (∀ c∈f,c.length=3) ∧
      f.length=6*(sampleBase r)^4 ∧ ¬Satisfiable f ∧
      BoundaryExpansion ((sampleBase r)^4) f r 1 2 := by
  let B := sampleBase r
  let n := B^4
  have seven : 7≤B := by unfold B sampleBase; omega
  have Br : r≤B := by unfold B sampleBase; omega
  have large : sampleScale r*(28*(2*r)^3)≤B := by unfold B sampleBase; omega
  have Bp : 0<B := by omega
  have n7 : 7≤n := Nat.le_trans seven (Nat.le_pow (by decide))
  have sat := sat_bound_half n7
  have exp := bad_bound_quarter (r := r) Bp Br large
  change 4*badBound n (6*n) r≤(8*n^3)^(6*n) at exp
  have pos : 0<(8*n^3)^(6*n) := Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have budget : 2^n*(7*n^3)^(6*n)+badBound n (6*n) r<(8*n^3)^(6*n) := by omega
  obtain ⟨f,mem,unsat,ex⟩ := exists_expanding_unsat budget
  obtain ⟨len,width,bd⟩ := formula_pool_mem.mp mem
  exact ⟨f,bd,width,len,unsat,ex⟩

theorem expanding_unsat_every_radius (r : Nat) :
    ∃ n f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧
      f.length=6*n ∧ ¬Satisfiable f ∧ BoundaryExpansion n f r 1 2 := by
  obtain ⟨f,h⟩ := expanding_unsat_at_sample_size r
  exact ⟨(sampleBase r)^4,f,h⟩

theorem sample_base_polynomial (r : Nat) : sampleBase r≤1799*(r+1)^5 := by
  let R := r+1
  have rp : 0<R := by omega
  have g : groupLimit r≤2*R^2 := by
    unfold groupLimit
    calc
      _ ≤ R*(2*R) := Nat.mul_le_mul_left R (by omega)
      _ = _ := by rw [Nat.pow_succ,Nat.pow_one]; ac_rfl
  have s : sampleScale r≤8*R^2 := by
    unfold sampleScale
    have e := Nat.mul_le_mul_left 4 g
    rwa [←Nat.mul_assoc] at e
  have q : 28*(2*r)^3≤224*R^3 := by
    calc
      _ ≤ 28*(2*R)^3 := Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left (by omega) 3)
      _ = _ := by rw [Nat.mul_pow,←Nat.mul_assoc]
  have p : sampleScale r*(28*(2*r)^3)≤1792*R^5 := by
    have e := Nat.mul_le_mul s q
    calc
      _ ≤ 8*R^2*(224*R^3) := e
      _ = _ := by rw [show 1792=8*224 by decide,Nat.pow_add R 2 3]; ac_rfl
  have small : 7+r≤7*R^5 := Nat.le_trans (by omega) (Nat.mul_le_mul_left 7 (Nat.le_pow (by decide)))
  unfold sampleBase
  change 7+r+sampleScale r*(28*(2*r)^3)≤1799*R^5
  omega

theorem sample_size_polynomial (r : Nat) :
    (sampleBase r)^4≤1799^4*(r+1)^20 := by
  have e := Nat.pow_le_pow_left (sample_base_polynomial r) 4
  rw [Nat.mul_pow,←Nat.pow_mul] at e
  exact e

/-- No fixed degree suffices for every width-three CNF.
The examples need not be found by efficient enumeration. -/
theorem width_three_unbounded_degree (d : Nat) :
    ∃ n f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧
      f.length=6*n ∧ ¬Satisfiable f ∧
      (∀ ss,Calculus.verify n d f ss=false) ∧ detect n d f=false := by
  let r := 4*(d+1)
  obtain ⟨n,f,bd,width,len,unsat,ex⟩ := expanding_unsat_every_radius r
  have rp : 0<r := by unfold r; omega
  have budget : 2*2*(d+1)≤1*r := by unfold r; omega
  exact ⟨n,f,bd,width,len,unsat,fun ss => expansion_no_refutation ex (by decide) rp budget ss,
    expansion_detect_false ex (by decide) rp budget⟩

/-- Explicit polynomial relation between the degree parameter
and the ambient size of a hard width-three family. -/
theorem width_three_quantitative (d : Nat) :
    ∃ n f,n≤1799^4*5^20*(d+1)^20 ∧ BooleanPolynomial.Bounded n f ∧
      (∀ c∈f,c.length=3) ∧ f.length=6*n ∧ ¬Satisfiable f ∧
      (∀ ss,Calculus.verify n d f ss=false) ∧ detect n d f=false := by
  let r := 4*(d+1)
  let n := (sampleBase r)^4
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_at_sample_size r
  have rp : 0<r := by unfold r; omega
  have budget : 2*2*(d+1)≤1*r := by unfold r; omega
  have bound : n≤1799^4*5^20*(d+1)^20 := by
    calc
      _ ≤ 1799^4*(r+1)^20 := sample_size_polynomial r
      _ ≤ 1799^4*(5*(d+1))^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold r; omega) 20)
      _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]
  exact ⟨n,f,bound,bd,width,len,unsat,fun ss => expansion_no_refutation ex (by decide) rp budget ss,
    expansion_detect_false ex (by decide) rp budget⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
