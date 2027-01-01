import PvsNP.BooleanPCBinomial

/-! The sharper binomial coefficient bound yields a linear
expansion radius for the finite sample model, with an explicit
absolute constant. This is a proof-system degree lower bound,
not an unrestricted computational lower bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open FiniteSampling
open Degree

def radiusConstant : Nat := (32*768)^4

theorem radius_constant_pos : 0<radiusConstant := by decide

theorem radius_constant_large : 1≤radiusConstant := by decide

/-- The cross-multiplied entropy estimate absorbs the denominator
k^k after bounding h^(3k-h) by (2k)^(3k-h). -/
theorem sharper_group_core {n k h : Nat} (kp : 0<k) (hh : h≤2*k) :
    (weightMasks (6*n) k).length*(weightMasks n h).length*h^(3*k)≤
      768^k*n^(k+h)*k^(2*k-h) := by
  let A := (weightMasks (6*n) k).length
  let B := (weightMasks n h).length
  let e := 2*k-h
  let q := 3*k-h
  have qeq : q=k+e := by unfold q e; omega
  have hq : h+q=3*k := by unfold q; omega
  have a : A*k^k≤(24*n)^k := by
    have t := weight_masks_entropy (6*n) k
    change A*k^k≤(4*(6*n))^k at t
    rwa [←Nat.mul_assoc] at t
  have b : B*h^h≤(4*n)^h := weight_masks_entropy n h
  have raw : k^k*(A*B*h^(3*k))≤(24*n)^k*(4*n)^h*h^q := by
    have x := Nat.mul_le_mul_right (h^q) (Nat.mul_le_mul a b)
    have eq : k^k*(A*B*h^(3*k))=(A*k^k*(B*h^h))*h^q := by
      rw [←hq,Nat.pow_add]
      ac_rfl
    rw [eq]
    exact x
  have c : (24*n)^k*(4*n)^h*h^q≤
      (24*n)^k*(4*n)^h*(2*k)^q :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh q)
  have pow2 : 4^h*2^q≤32^k := by
    have eq : 4^h*2^q=2^(2*h+q) := by
      rw [show 4=2^2 by decide,←Nat.pow_mul,←Nat.pow_add]
    rw [eq,show 32=2^5 by decide,←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold q
    omega
  have const : (24*n)^k*(4*n)^h*(2*k)^q≤
      k^k*(768^k*n^(k+h)*k^e) := by
    rw [Nat.mul_pow 24 n k,Nat.mul_pow 4 n h,Nat.mul_pow 2 k q,
      Nat.pow_add n k h]
    calc
      _ = (4^h*2^q)*(24^k*(n^k*n^h)*k^q) := by ac_rfl
      _ ≤ 32^k*(24^k*(n^k*n^h)*k^q) :=
        Nat.mul_le_mul_right _ pow2
      _ = _ := by rw [qeq,Nat.pow_add k k e,show 768=32*24 by decide,Nat.mul_pow]; ac_rfl
  apply Nat.le_of_mul_le_mul_left (c := k^k) _ (Nat.pow_pos kp)
  exact Nat.le_trans raw (Nat.le_trans c const)

theorem stronger_group_scaled {n k h : Nat}
    (kp : 0<k) (hr : 4*h<7*k) (nk : radiusConstant*k≤n) :
    32^k*groupContribution n (6*n) k h≤(8*n^3)^(6*n) := by
  have hh : h≤2*k := by omega
  let t := 8*n^3
  let m := 6*n
  let e := 2*k-h
  have ke : k≤4*e := by unfold e; omega
  have en : k+h+e=3*k := by unfold e; omega
  have kN : k≤n := Nat.le_trans
    (by have x := Nat.mul_le_mul_right k radius_constant_large; simpa using x) nk
  have km : k≤m := by unfold m; omega
  have npos : 0<n := by omega
  have econst : (32*768)^k*k^e≤n^e := by
    have a : (32*768)^k≤radiusConstant^e := by
      unfold radiusConstant
      rw [←Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) ke
    calc
      _ ≤ radiusConstant^e*k^e := Nat.mul_le_mul_right _ a
      _ = (radiusConstant*k)^e := (Nat.mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left nk e
  have scaled : 32^k*((weightMasks m k).length*(weightMasks n h).length*(8*h^3)^k)≤t^k := by
    have a := sharper_group_core (n := n) kp hh
    rw [Nat.mul_pow 8 (h^3) k,←Nat.pow_mul]
    calc
      _ = (32^k*8^k)*((weightMasks m k).length*(weightMasks n h).length*h^(3*k)) := by ac_rfl
      _ ≤ (32^k*8^k)*(768^k*n^(k+h)*k^e) := Nat.mul_le_mul_left _ a
      _ = 8^k*(((32*768)^k*k^e)*n^(k+h)) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ 8^k*(n^e*n^(k+h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ econst)
      _ = t^k := by
        unfold t
        rw [←Nat.pow_add,show e+(k+h)=3*k by omega,Nat.mul_pow,Nat.pow_mul]
  change 32^k*groupContribution n m k h≤t^m
  unfold groupContribution
  rw [←Nat.mul_assoc]
  calc
    _ ≤ t^k*t^(m-k) := Nat.mul_le_mul_right _ scaled
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le km]

/-- The number of neighbor sizes at fixed k. -/
theorem group_sizes_bound (k : Nat) (kp : 0<k) : 2*k+1≤4^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      have e := Nat.mul_le_mul_right 4 (ih (by omega))
      rw [Nat.pow_succ]
      omega

def radiusRow (n r k : Nat) : Nat :=
  (((List.range (2*r+1)).filter fun h => 4*h<7*k).map
    fun h => groupContribution n (6*n) k h).sum

theorem radius_row_scaled {n r k : Nat} (kp : 0<k) (nk : radiusConstant*k≤n) :
    8^k*radiusRow n r k≤(8*n^3)^(6*n) := by
  let hs := (List.range (2*r+1)).filter fun h => 4*h<7*k
  let T := (8*n^3)^(6*n)
  have nd : hs.Nodup := List.Pairwise.filter _ List.nodup_range
  have sub : hs⊆List.range (2*k+1) := by
    intro h hm
    have le := of_decide_eq_true (List.mem_filter.mp hm).2
    exact List.mem_range.mpr (by omega)
  have count : hs.length≤4^k :=
    Nat.le_trans (by simpa using nd.length_le_of_subset sub) (group_sizes_bound k kp)
  have sum : 32^k*radiusRow n r k≤hs.length*T := by
    change 32^k*(hs.map fun h => groupContribution n (6*n) k h).sum≤_
    rw [sum_scale,←sum_const hs T]
    apply sum_le_sum
    intro h hh
    exact stronger_group_scaled kp (of_decide_eq_true (List.mem_filter.mp hh).2) nk
  have e := Nat.le_trans sum (Nat.mul_le_mul_right T count)
  rw [show 32=4*8 by decide,Nat.mul_pow,Nat.mul_assoc] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.pow_pos (by decide))

theorem bad_bound_radius_rows (n r : Nat) :
    badBound n (6*n) r=
      (((List.range (r+1)).filter fun k => 0<k).map fun k => radiusRow n r k).sum := by
  rw [bad_bound_grouped]
  unfold badGroups
  rw [sum_flatmap]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [List.map_map,Function.comp_def,radiusRow]

/-- A scaled integer geometric sum. This small bound is independent
of any asymptotic argument. -/
theorem reverse_eight_sum (r : Nat) :
    4*((List.range r).map fun j => 8^(r-(j+1))).sum≤8^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Nat.succ_sub_succ_eq_sub,Function.comp_def,Nat.succ_eq_add_one,
      Nat.sub_zero]
    rw [Nat.pow_succ]
    have e : 4*((List.range r).map fun j => 8^(r-(j+1))).sum≤8^r := ih
    omega

theorem bad_bound_linear_quarter {n r : Nat} (nr : radiusConstant*r≤n) :
    4*badBound n (6*n) r≤(8*n^3)^(6*n) := by
  let T := (8*n^3)^(6*n)
  rw [bad_bound_radius_rows]
  let ks := (List.range (r+1)).filter fun k => 0<k
  change 4*(ks.map fun k => radiusRow n r k).sum≤T
  have sums : ∀ k∈ks,8^r*radiusRow n r k≤8^(r-k)*T := by
    intro k hm
    obtain ⟨km,kp⟩ := List.mem_filter.mp hm
    have kr : k≤r := by have l := List.mem_range.mp km; omega
    have nk : radiusConstant*k≤n := Nat.le_trans (Nat.mul_le_mul_left _ kr) nr
    have a := radius_row_scaled (r := r) (of_decide_eq_true kp) nk
    have b := Nat.mul_le_mul_left (8^(r-k)) a
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel kr] at b
    exact b
  have le : 8^r*(ks.map fun k => radiusRow n r k).sum≤
      T*(ks.map fun k => 8^(r-k)).sum := by
    rw [sum_scale,sum_scale]
    apply sum_le_sum
    intro k hk
    rw [Nat.mul_comm T]
    exact sums k hk
  have ksEq : ks=(List.range r).map Nat.succ := by
    unfold ks
    rw [List.range_succ_eq_map,List.filter_cons]
    simp only [Nat.lt_irrefl,decide_false,Bool.false_eq_true,ite_false]
    apply List.filter_eq_self.mpr
    intro k hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    simp
  have geom : 4*(ks.map fun k => 8^(r-k)).sum≤8^r := by
    rw [ksEq,List.map_map]
    exact reverse_eight_sum r
  have scaled := Nat.mul_le_mul_left 4 le
  have combined : 8^r*(4*(ks.map fun k => radiusRow n r k).sum)≤8^r*T := by
    calc
      _ = 4*(8^r*(ks.map fun k => radiusRow n r k).sum) := by ac_rfl
      _ ≤ 4*(T*(ks.map fun k => 8^(r-k)).sum) := scaled
      _ = T*(4*(ks.map fun k => 8^(r-k)).sum) := by ac_rfl
      _ ≤ T*8^r := Nat.mul_le_mul_left _ geom
      _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left combined (Nat.pow_pos (by decide))

/-- For every ambient size n≥7, the finite sample contains an
unsatisfiable instance expanding at each radius r≤n/C. -/
theorem expanding_unsat_linear_radius {n r : Nat} (n7 : 7≤n) (nr : radiusConstant*r≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ BoundaryExpansion n f r 1 2 := by
  have a := sat_bound_half n7
  have b := bad_bound_linear_quarter nr
  have pos : 0<(8*n^3)^(6*n) := Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have budget : 2^n*(7*n^3)^(6*n)+badBound n (6*n) r<(8*n^3)^(6*n) := by omega
  obtain ⟨f,mem,unsat,ex⟩ := exists_expanding_unsat budget
  obtain ⟨len,width,bd⟩ := formula_pool_mem.mp mem
  exact ⟨f,bd,width,len,unsat,ex⟩

/-- Linear degree lower bound for a fixed-width formula in the
actual checker, with the same consequence for exact closure. -/
theorem width_three_linear_degree {n d : Nat}
    (n7 : 7≤n) (nd : radiusConstant*(4*(d+1))≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ (∀ ss,Calculus.verify n d f ss=false) ∧ detect n d f=false := by
  let r := 4*(d+1)
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 nd
  have rp : 0<r := by unfold r; omega
  have budget : 2*2*(d+1)≤1*r := by unfold r; omega
  exact ⟨f,bd,width,len,unsat,fun ss => expansion_no_refutation ex (by decide) rp budget ss,
    expansion_detect_false ex (by decide) rp budget⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
