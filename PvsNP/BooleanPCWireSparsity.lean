import PvsNP.BooleanPCSemanticDensity

/-! Canonical coefficient supports and semantic clause density from
the actual expanded wire functions, counting distinct variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints)
open VariableElimination (has strip)
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

theorem normal_support_subset {n : Nat} {p q : Poly}
    (normal : NormalRow p) (pf : Fits n p) (qf : Fits n q)
    (eq : Equivalent n p q) : p.map Prod.fst ⊆ q.map Prod.fst := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  have coeff := equivalent_coeff pf qf eq t.1 (pf t ht)
  rw [coefficient_unique normal.1 ht,normal.2 t ht,odd_one] at coeff
  apply Classical.byContradiction
  intro no
  have absent : ∀ u∈q,u.1≠t.1 := by
    intro u hu e
    exact no (List.mem_map.mpr ⟨u,hu,e⟩)
  rw [coefficient_absent absent,odd_zero] at coeff
  contradiction

theorem normal_length_le {n : Nat} {p q : Poly}
    (normal : NormalRow p) (pf : Fits n p) (qf : Fits n q)
    (eq : Equivalent n p q) : p.length≤q.length := by
  have nd : (p.map Prod.fst).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact normal.1
  simpa using nd.length_le_of_subset (normal_support_subset normal pf qf eq)

theorem normal_length_eq {n : Nat} {p q : Poly}
    (pn : NormalRow p) (qn : NormalRow q) (pf : Fits n p) (qf : Fits n q)
    (eq : Equivalent n p q) : p.length=q.length :=
  Nat.le_antisymm (normal_length_le pn pf qf eq)
    (normal_length_le qn qf pf (fun a al => (eq a al).symm))

/-- One factor per distinct variable, including the exact tautological
case (both signs) and the absent-variable case (one). -/
def scopedFactor (n : Nat) (w : Nat→Poly) (c : Clause) (x : Nat) : Poly :=
  if has x true c then
    if has x false c then [] else wireLiteral n w ⟨x,true⟩
  else if has x false c then wireLiteral n w ⟨x,false⟩ else constant n 1

def scopedProduct (n : Nat) (w : Nat→Poly) (c : Clause) : List Nat→Poly
  | [] => constant n 1
  | x::xs => reduce (mul (scopedFactor n w c x) (scopedProduct n w c xs))

theorem wire_literal_length {n K : Nat} {w : Nat→Poly} (l : Literal)
    (cap : (w l.index).length≤K) : (wireLiteral n w l).length≤K+1 := by
  unfold wireLiteral
  split
  · have h := reduction_length_le (constant n 1++w l.index)
    simp only [List.length_append] at h
    change (reduce (constant n 1++w l.index)).length≤1+(w l.index).length at h
    omega
  · exact Nat.le_trans (reduction_length_le _) (by omega)

theorem scoped_factor_fit {n k : Nat} {w : Nat→Poly}
    (cap : ∀ i,degreeOK n k (w i)=true) (c : Clause) (x : Nat) :
    Fits n (scopedFactor n w c x) := by
  unfold scopedFactor
  split <;> split
  · simp [Fits]
  · exact degreeOK_fits (wire_literal_cap cap _)
  · exact degreeOK_fits (wire_literal_cap cap _)
  · exact fits_constant _ _

theorem scoped_factor_length {n K : Nat} {w : Nat→Poly} {c : Clause} {x : Nat}
    (cap : (w x).length≤K) : (scopedFactor n w c x).length≤K+1 := by
  unfold scopedFactor
  split <;> split
  · simp
  · exact wire_literal_length _ cap
  · exact wire_literal_length _ cap
  · change 1≤K+1
    omega

theorem scoped_product_fit {n k : Nat} {w : Nat→Poly}
    (cap : ∀ i,degreeOK n k (w i)=true) (c : Clause) (xs : List Nat) :
    Fits n (scopedProduct n w c xs) := by
  induction xs with
  | nil => exact fits_constant _ _
  | cons x xs ih => exact fits_reduce (fits_mul (scoped_factor_fit cap c x) ih)

theorem scoped_product_length {n K : Nat} {w : Nat→Poly} (c : Clause) (xs : List Nat)
    (cap : ∀ x∈xs,(w x).length≤K) :
    (scopedProduct n w c xs).length≤(K+1)^xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := normalized_mul_length (scopedFactor n w c x) (scopedProduct n w c xs)
    exact Nat.le_trans h (by
      rw [List.length_cons,Nat.pow_succ,Nat.mul_comm ((K+1)^xs.length) (K+1)]
      exact Nat.mul_le_mul (scoped_factor_length (cap x (by simp))) (ih (fun y hy => cap y (by simp [hy]))))

theorem scoped_factor_eval {n m start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (c : Clause) {x : Nat} (hx : x<m) :
    odd (eval a (scopedFactor n (chargedWires n m start gs) c x))=
      !has x (value (liftedRun n m start gs a) x) c := by
  have t := circuit_sub_literal_eval (l := ⟨x,true⟩) al wf sm hx
  have f := circuit_sub_literal_eval (l := ⟨x,false⟩) al wf sm hx
  change odd (eval a (wireLiteral n (chargedWires n m start gs) ⟨x,true⟩))=
    !(value (liftedRun n m start gs a) x==true) at t
  change odd (eval a (wireLiteral n (chargedWires n m start gs) ⟨x,false⟩))=
    !(value (liftedRun n m start gs a) x==false) at f
  cases ht : has x true c <;> cases hf : has x false c <;>
    cases b : value (liftedRun n m start gs a) x <;>
    simp [scopedFactor,ht,hf,b,t,f,const_eval_odd al,eval,odd_zero]

theorem scoped_product_eval {n m start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (c : Clause) (xs : List Nat) (bd : ∀ x∈xs,x<m) :
    odd (eval a (scopedProduct n (chargedWires n m start gs) c xs)) =
      xs.all (fun x => !has x (value (liftedRun n m start gs a) x) c) := by
  induction xs with
  | nil => exact const_eval_odd al
  | cons x xs ih =>
    have fit := scoped_factor_fit (charged_wires_cap n m start gs) c x
    have rest := scoped_product_fit (charged_wires_cap n m start gs) c xs
    rw [scopedProduct,odd_reduce,eval_mul (al ▸ fit) (al ▸ rest),odd_mul,
      scoped_factor_eval al wf sm c (bd x (by simp)),ih (fun y hy => bd y (by simp [hy]))]
    rfl

theorem scope_member {c : Clause} {x : Nat} :
    x∈InterfaceTable.clauseScope c ↔ ∃ l∈c,l.index=x := by
  simp [InterfaceTable.clauseScope,List.mem_map]

theorem scope_false_exact (a : Bits) (c : Clause) :
    (InterfaceTable.clauseScope c).all (fun x => !has x (value a x) c)= !clauseSat a c := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h
    cases e : clauseSat a c
    · rfl
    · obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp e
      have eq : value a l.index=l.positive := by simpa [litSat,value] using yes
      have present := (VariableElimination.has_exact l.index (value a l.index) c).mpr ⟨l,hl,rfl,eq.symm⟩
      have no := h l.index (scope_member.mpr ⟨l,hl,rfl⟩)
      simp [present] at no
  · intro h x _
    cases e : has x (value a x) c
    · rfl
    · obtain ⟨l,hl,eq,b⟩ := (VariableElimination.has_exact _ _ _).mp e
      have yes : clauseSat a c=true := List.any_eq_true.mpr ⟨l,hl,by
        change (value a l.index==l.positive)=true
        rw [eq,b]
        simp⟩
      simp [yes] at h

theorem semantic_row_scope_product {n m start : Nat} {gs : List Gate} {c : Clause}
    (wf : WellFormed start gs) (sm : start+gs.length≤m) (bd : ∀ l∈c,l.index<m) :
    Equivalent n (semanticRow n m start gs c)
      (scopedProduct n (chargedWires n m start gs) c (InterfaceTable.clauseScope c)) := by
  intro a al
  have bl := lifted_run_length n m start gs a
  have fit : ∀ x∈InterfaceTable.clauseScope c,x<m := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := scope_member.mp hx
    exact bd l hl
  rw [semantic_row_eval al wf sm,scoped_product_eval al wf sm c _ fit,scope_false_exact,
    reduced_false_eval bl bd]
  unfold ResolutionProof.falseVal
  cases clauseSat (liftedRun n m start gs a) c <;> rfl

/-- Unlike a literal-occurrence bound, the exponent is the number of
distinct variables, even with repetitions or opposite signs. -/
theorem semantic_row_wire_length {n m start K : Nat} {gs : List Gate} {c : Clause}
    (wf : WellFormed start gs) (sm : start+gs.length≤m) (bd : ∀ l∈c,l.index<m)
    (cap : ∀ i<m,(chargedWires n m start gs i).length≤K) :
    (semanticRow n m start gs c).length≤(K+1)^clauseWidth c := by
  have h := normal_length_le (semantic_row_normal n m start gs c)
    (semantic_row_fit n m start gs c)
    (scoped_product_fit (charged_wires_cap n m start gs) c _)
    (semantic_row_scope_product wf sm bd)
  exact Nat.le_trans h (scoped_product_length c _ (fun i hi => by
    obtain ⟨l,hl,rfl⟩ := scope_member.mp hi
    exact cap l.index (bd l hl)))


theorem charged_wire_normal (n m start : Nat) (gs : List Gate) (i : Nat) :
    NormalRow (chargedWires n m start gs i) := by
  unfold chargedWires
  split
  · exact normal_reduce _
  · simp [NormalRow,Unique]

/-- Forward and backward normalized expansions have precisely the
same sparsity, independently of monomial ordering. -/
theorem forward_backward_wire_length {n start : Nat} {gs : List Gate}
    (wf : WellFormed start gs) {i : Nat} (hi : i<start+gs.length) :
    (wireNetwork n start (varPoly n) gs i).length=
      (chargedWires n (start+gs.length) start gs i).length :=
  normal_length_eq (wire_network_normal (var_normal n) gs i)
    (charged_wire_normal n _ start gs i)
    (degreeOK_fits (wire_network_cap (var_cap n) gs i))
    (degreeOK_fits (charged_wires_cap n _ start gs i))
    (forward_backward_wire wf hi)

def wireDensityValue (n start : Nat) (gs : List Gate) : Nat :=
  max 1 (((List.range gs.length).map fun j =>
    (wireNetwork n start (varPoly n) gs (start+j)).length).foldr max 0)

theorem wire_density_positive (n start : Nat) (gs : List Gate) :
    1≤wireDensityValue n start gs := Nat.le_max_left _ _

theorem forward_wire_density_le (n start : Nat) (gs : List Gate) (i : Nat) :
    (wireNetwork n start (varPoly n) gs i).length≤wireDensityValue n start gs := by
  by_cases low : i<start
  · rw [wire_network_outside n start (varPoly n) gs i (Or.inl low)]
    exact wire_density_positive _ _ _
  · by_cases high : start+gs.length≤i
    · rw [wire_network_outside n start (varPoly n) gs i (Or.inr high)]
      exact wire_density_positive _ _ _
    · have j : i-start<gs.length := by omega
      have idx : start+(i-start)=i := by omega
      have mem : (wireNetwork n start (varPoly n) gs i).length∈
          (List.range gs.length).map (fun j => (wireNetwork n start (varPoly n) gs (start+j)).length) :=
        List.mem_map.mpr ⟨i-start,List.mem_range.mpr j,by rw [idx]⟩
      exact Nat.le_trans (PvsNP.Criterion.le_max mem) (Nat.le_max_right _ _)

theorem wire_density_exact {n start K : Nat} {gs : List Gate} (kp : 1≤K) :
    wireDensityValue n start gs≤K ↔
      ∀ i, start≤i → i<start+gs.length →
        (wireNetwork n start (varPoly n) gs i).length≤K := by
  constructor
  · intro h i _ _
    exact Nat.le_trans (forward_wire_density_le n start gs i) h
  · intro h
    apply Nat.max_le.mpr
    refine ⟨kp,max_list_le ?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    exact h (start+j) (by omega) (by have e := List.mem_range.mp hj; omega)

theorem charged_wire_density_le {n start : Nat} {gs : List Gate}
    (wf : WellFormed start gs) {i : Nat} (hi : i<start+gs.length) :
    (chargedWires n (start+gs.length) start gs i).length≤wireDensityValue n start gs := by
  rw [←forward_backward_wire_length wf hi]
  exact forward_wire_density_le n start gs i

def erWireDensity (n : Nat) (f : Formula) (p : ExtendedResolution.Certificate) : Nat :=
  wireDensityValue n (formulaCode f).length p.gates

/-- Measured wire sparsity times actual distinct-variable width bounds
the entire all-strip density of an accepted ER certificate. -/
theorem er_density_le_wire_power {n W : Nat} {f : Formula} {p : ExtendedResolution.Certificate}
    (checked : ExtendedResolution.verify f p=true) (width : ERWidth f p W) :
    erDensityValue n f p≤(erWireDensity n f p+1)^W := by
  obtain ⟨valid,_⟩ := ExtendedResolution.verify_exact.mp checked
  obtain ⟨out,run,ow⟩ := width
  let start := (formulaCode f).length
  let m := start+p.records.length
  have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
  have plen : p.gates.length=p.records.length := by simp [ExtendedResolution.Certificate.gates]
  have sm : start+p.gates.length≤m := by rw [plen]; exact Nat.le_refl _
  have fb := extension_cnf_bounded (fun c hc l hl => lit_lt_formula hc hl) wf sm
  have ob := ResolutionProof.Mask.run_bounded run fb
  have cap : ∀ i<m,(chargedWires n m start p.gates i).length≤erWireDensity n f p := by
    intro i hi
    rw [show m=start+p.gates.length by rw [plen]]
    exact charged_wire_density_le wf (by omega)
  have rowbound (c : Clause) (bd : ∀ l∈c,l.index<m) (cw : clauseWidth c≤W) :
      (semanticRow n m start p.gates c).length≤(erWireDensity n f p+1)^W :=
    Nat.le_trans (semantic_row_wire_length wf sm bd cap)
      (Nat.pow_le_pow_right (by omega) cw)
  apply (er_density_exact checked).mp
  refine ⟨out,run,?_⟩
  intro c hc
  refine ⟨rowbound c (ob c hc) (ow c hc),?_⟩
  intro x
  exact rowbound (strip x c) (fun l hl => ob c hc l (List.mem_filter.mp hl).1)
    (Nat.le_trans (scope_strip_le x c) (ow c hc))


/-- The same hard formula works for all actual certificates and all
width bounds; the exponent is the observed clause width, not input
width. -/
theorem width_three_er_wire_size_tradeoff {q : Nat} (qp : 0<q) :
    let n := sparseFamilyDimension q
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedResolution.Certificate,
        ExtendedResolution.verify f p=true → ∀ W,ERWidth f p W →
        let R := (erWireDensity n f p+1)^W
        2^q≤(f.length+4*p.records.length)*R+p.steps.length*semanticStepBudget n R+1 := by
  obtain ⟨f,bd,width,len,unsat,hard⟩ := width_three_er_sparse_tradeoff qp
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p ok W w
  exact hard p ok _ ((er_density_exact ok).mpr (er_density_le_wire_power ok w))

/-- For every fixed width cap W and common polynomial, some width-three
UNSAT input has no accepted proof under all three resource caps.
This does not constrain unrestricted-width proof size alone. -/
theorem er_no_joint_wire_polynomial (W coef degree : Nat) :
    ∃ n f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedResolution.Certificate,
        ExtendedResolution.verify f p=true → ERWidth f p W →
        let L := coef*((formulaCode f).length+1)^degree
        L<p.records.length ∨ L<p.steps.length ∨ L<erWireDensity n f p := by
  obtain ⟨n,f,bd,width,len,unsat,hard⟩ :=
    er_no_joint_polynomial ((coef+1)^(W+1)) (degree*(W+1))
  refine ⟨n,f,bd,width,len,unsat,?_⟩
  intro p ok w
  dsimp only
  apply Classical.byContradiction
  intro no
  let N := (formulaCode f).length+1
  let L := coef*N^degree
  let B := (coef+1)*N^degree
  have g : p.records.length≤L := by dsimp [L,N]; omega
  have t : p.steps.length≤L := by dsimp [L,N]; omega
  have k : erWireDensity n f p≤L := by dsimp [L,N]; omega
  have one : 1≤N^degree := Nat.one_le_pow _ _ (by simp [N])
  have LB : L+1≤B := by
    unfold L B
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have Bp : 1≤B := by omega
  have big : B≤B^(W+1) := by
    have e := Nat.pow_le_pow_right Bp (show 1≤W+1 by omega)
    simpa only [Nat.pow_one] using e
  have cap : (erWireDensity n f p+1)^W≤B^(W+1) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega : erWireDensity n f p+1≤B) W)
      (Nat.pow_le_pow_right Bp (by omega))
  have dens := Nat.le_trans (er_density_le_wire_power ok w) cap
  have eq : B^(W+1)=(coef+1)^(W+1)*N^(degree*(W+1)) := by
    unfold B
    rw [Nat.mul_pow,←Nat.pow_mul]
  have g' : p.records.length≤B^(W+1) := by omega
  have t' : p.steps.length≤B^(W+1) := by omega
  rw [eq] at g' t' dens
  have h := hard p ok
  change (coef+1)^(W+1)*N^(degree*(W+1))<p.records.length ∨
    (coef+1)^(W+1)*N^(degree*(W+1))<p.steps.length ∨
    (coef+1)^(W+1)*N^(degree*(W+1))<erDensityValue n f p at h
  omega

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
