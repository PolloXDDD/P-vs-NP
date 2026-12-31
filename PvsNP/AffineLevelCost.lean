import PvsNP.AffineLevelTable

/-! The shared table makes one Gaussian intersection request for
each nonempty preceding-level entry at a head extension. A binomial
budget bounds these requests independently of the ambient dimension. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union

theorem binom_le_pow (m k : Nat) : binom m k≤m^k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.zero_le _
  | succ m ih =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      rw [binom]
      calc
        binom m k+binom m (k+1)≤m^k+m^(k+1) := Nat.add_le_add (ih k) (ih (k+1))
        _=m^k*(m+1) := by rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one]; omega
        _≤(m+1)^k*(m+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
        _=(m+1)^(k+1) := (Nat.pow_succ _ _).symm

theorem binom_sum_poly {m : Nat} (pos : 0<m) (k : Nat) : binomSum m k≤k*m^k := by
  induction k with
  | zero => simp [binomSum]
  | succ k ih =>
    rw [binomSum]
    have le := Nat.mul_le_mul_left k (Nat.pow_le_pow_right pos (show k≤k+1 by omega))
    have b := binom_le_pow m (k+1)
    rw [Nat.add_mul,Nat.one_mul]
    omega

def lengthSum (ls : List Events) : Nat := (ls.map List.length).sum

theorem length_sum_snoc (ls : List Events) (es : Events) :
    lengthSum (ls++[es])=lengthSum ls+es.length := by simp [lengthSum,List.map_append,List.sum_append]

theorem table_output_bound (n d : Nat) (es : Events) :
    lengthSum (levelTable n d es)≤binomSum es.length d := by
  rw [level_table_exact]
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [level_list_snoc,length_sum_snoc,Nat.zero_add,binomSum]
    exact Nat.add_le_add ih (level_length n es d)

def extendCost (prev : Events) : List Events → Nat
  | [] => 0
  | cs::rest => prev.length+extendCost cs rest

theorem extend_cost_exact (n : Nat) (es : Events) (i d : Nat) :
    extendCost (level n es i) (levelList n es (i+1) d)=lengthSum (levelList n es i d) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    change (level n es i).length+extendCost (level n es (i+1)) (levelList n es (i+1+1) d)=
      (level n es i).length+lengthSum (levelList n es (i+1) d)
    rw [ih]

def tableCost (n depth : Nat) : Events → Nat
  | [] => 0
  | _::es =>
    tableCost n depth es+
      (match levelTable n depth es with
       | [] => 0
       | first::rest => extendCost first rest)

theorem binom_sum_succ (m k : Nat) :
    binomSum (m+1) (k+1)=binomSum m (k+1)+1+binomSum m k := by
  induction k with
  | zero =>
    simp only [binomSum,Nat.zero_add,binom_one]
  | succ k ih =>
    rw [binomSum,ih,binom]
    change binomSum m (k+1)+1+binomSum m k+(binom m (k+1)+binom m (k+2))=
      (binomSum m (k+1)+binom m (k+2))+1+(binomSum m k+binom m (k+1))
    omega

theorem table_cost_bound (n d : Nat) (es : Events) :
    tableCost n (d+1) es+es.length≤binomSum es.length (d+1) := by
  induction es with
  | nil =>
    change 0≤binomSum 0 (d+1)
    exact Nat.zero_le _
  | cons s es ih =>
    rw [tableCost,level_table_exact]
    change tableCost n (d+1) es+extendCost (level n es 0) (levelList n es 1 d)+(es.length+1)≤
      binomSum (es.length+1) (d+1)
    rw [extend_cost_exact,binom_sum_succ]
    have h := table_output_bound n d es
    rw [level_table_exact] at h
    omega

/-- Fixed-depth table construction uses at most d*m^d intersection
requests. Its actual bound is the sum of the indexed subset counts. -/
theorem table_cost_poly {n d : Nat} {es : Events} (pos : 0<es.length) :
    tableCost n (d+1) es≤(d+1)*es.length^(d+1) := by
  have h := table_cost_bound n d es
  have p := binom_sum_poly pos (d+1)
  omega

end PvsNP.CNF.Affine.Union
