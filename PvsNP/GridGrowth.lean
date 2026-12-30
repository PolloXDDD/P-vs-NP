import PvsNP.GridOrder

/-! The all-orders width lower bound is superpolynomial even in
the concrete unary-return CNF encoding. This is an explicit quantified
statement over every coefficient and degree, not an asymptotic slogan. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Grid

theorem grid_code_simple {n : Nat} (pos : 0<n) :
    (formulaCode (graphFormula (edges n))).length+1≤32*(n*n)*(n*n) := by
  let q := n*n
  have qpos : 1≤q := Nat.mul_le_mul (show 1≤n by omega) (show 1≤n by omega)
  have edgeLe : n*(n-1)≤q := Nat.mul_le_mul_left n (by omega)
  have h₁ : 2*q+4≤6*q := by omega
  have h₂ : 2*(2*(n*(n-1)))≤4*q := by omega
  have h₃ : 2*(n*(n-1))+1≤3*q := by omega
  have prod := Nat.mul_le_mul h₁ h₂
  have b := grid_code_bound n
  change (formulaCode (graphFormula (edges n))).length≤
    (2*q+4)*(2*(2*(n*(n-1))))+2*(n*(n-1)) at b
  have c : 3*q≤3*q*q := by
    have z := Nat.mul_le_mul_left (3*q) qpos
    simpa using z
  calc
    _ ≤ (2*q+4)*(2*(2*(n*(n-1))))+2*(n*(n-1))+1 := by omega
    _ ≤ (6*q)*(4*q)+3*q := by omega
    _ ≤ (6*q)*(4*q)+3*q*q := by omega
    _ = 27*q*q := by
      have eq : (6*q)*(4*q)=(6*4)*q*q := by ac_rfl
      rw [eq]
      change 24*q*q+3*q*q=27*q*q
      rw [←Nat.add_mul,←Nat.add_mul]
    _ ≤ 32*q*q := Nat.mul_le_mul_right q (Nat.mul_le_mul_right q (by decide))

theorem code_power (t : Nat) :
    (formulaCode (graphFormula (edges (8*2^t)))).length+1 ≤ 2^(4*t+17) := by
  have pos : 0<8*2^t := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have h := grid_code_simple pos
  have e : 32*(8*2^t*(8*2^t))*(8*2^t*(8*2^t))=2^(4*t+17) := by
    have eight : 8=2^3 := by decide
    have thirtytwo : 32=2^5 := by decide
    rw [eight,thirtytwo]
    simp only [←Nat.pow_add]
    congr 1
    omega
  simpa only [e] using h

theorem exp_beats_affine (a b : Nat) : ∃ m, a*m+b<2^m := by
  let t := a+b+2
  let m := 2*t+2
  have ht : 2≤t := by omega
  have ha : a≤t := by omega
  have hb : b≤t := by omega
  have bound := Nat.mul_le_mul_right m ha
  have big : 3*t≤2*t*t := by
    have h := Nat.mul_le_mul_right t (show 3≤2*t by omega)
    exact h
  have tprod : t*m=2*t*t+2*t := by
    unfold m
    rw [Nat.mul_add,Nat.mul_left_comm t 2 t,Nat.mul_comm t 2,Nat.mul_assoc]
  have eq4 : 4*t*t=2*t*t+2*t*t := by
    rw [←Nat.add_mul,←Nat.add_mul]
  have lin : a*m+b≤4*t*t := by rw [eq4]; omega
  have pow : t<2^t := Nat.lt_two_pow_self
  have p : t*t<(2^t)*(2^t) := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right pow (by omega))
    (Nat.mul_le_mul_left _ (Nat.le_of_lt pow))
  have four := Nat.mul_lt_mul_of_pos_left p (show 0<4 by decide)
  have eq : 4*(2^t*2^t)=2^m := by
    unfold m
    rw [←Nat.pow_add,Nat.mul_comm 4,show 4=2^2 by decide,←Nat.pow_add]
    congr 1
    omega
  refine ⟨m, Nat.lt_of_le_of_lt lin ?_⟩
  rw [Nat.mul_assoc]
  exact eq ▸ four

/-- Every polynomial width cap in the encoded formula length fails
for some square-grid formula, even if its variable order is chosen
separately. This does not lower-bound arbitrary SAT algorithms. -/
theorem no_poly_ordered_width (coef degree : Nat) :
    ∃ n, 2≤n ∧ ∀ w (d : Diagram w) xs, Order n xs → RepresentsOrder d n xs →
      coef*((formulaCode (graphFormula (edges n))).length+1)^degree<w := by
  obtain ⟨t,ht⟩ := exp_beats_affine (4*degree) (coef+17*degree)
  let n := 8*2^t
  have one : 1≤2^t := Nat.one_le_pow _ _ (by decide)
  have hn : 2≤n := by omega
  refine ⟨n,hn,fun w d xs valid correct => ?_⟩
  have lower := grid_all_orders d xs hn valid correct
  have exp : (n+7)/8=2^t := by omega
  rw [exp] at lower
  have code := code_power t
  have cp := Nat.pow_le_pow_left code degree
  have coeff : coef≤2^coef := Nat.le_of_lt Nat.lt_two_pow_self
  have b := Nat.mul_le_mul coeff cp
  change coef*((formulaCode (graphFormula (edges n))).length+1)^degree≤
    2^coef*(2^(4*t+17))^degree at b
  rw [←Nat.pow_mul,←Nat.pow_add] at b
  have e : coef+(4*t+17)*degree=4*degree*t+(coef+17*degree) := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm t degree,←Nat.mul_assoc]
    omega
  rw [e] at b
  exact Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt b (Nat.pow_lt_pow_right (by decide) ht)) lower

end PvsNP.CNF.DecisionDiagram.Grid
