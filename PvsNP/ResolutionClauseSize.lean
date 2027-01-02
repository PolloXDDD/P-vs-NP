import PvsNP.ResolutionFullReplay

/-! A tautological input has an empty reduced polynomial. For
non-tautological inputs, deleting the first literal never increases
the reduced term count. This avoids charging an exponential hidden
suffix expansion for a compressed tautological input. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly eval clauseFalse clauseSat litSat mul literalFalse)
open PvsNP.CircuitCNF (constraints WellFormed)
open BooleanPolynomial.Calculus (reduce Equivalent fits_reduce odd_reduce)
open BooleanPolynomial.Calculus.Closure (restrictPoly eval_restrict set_value set_other)
open BooleanPolynomial.Degree (odd)
open DecisionSimplify (taut)
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

theorem clause_odd_eval {n : Nat} {a : Bits} {c : Clause}
    (al : a.length=n) (bd : ∀ l∈c,l.index<n) :
    odd (eval a (clauseFalse n c))= !clauseSat a c := by
  subst n
  rw [BooleanPolynomial.eval_clause_false a c bd]
  cases clauseSat a c <;> rfl

theorem taut_clause_reduce_empty {n : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<n) (ht : taut c=true) :
    reduce (clauseFalse n c)=[] := by
  have e : Equivalent n (clauseFalse n c) [] := by
    intro a al
    rw [clause_odd_eval al bd]
    have h := DecisionSimplify.taut_holds ht (value a)
    obtain ⟨l,hl,he⟩ := h
    have sat : clauseSat a c=true := List.any_eq_true.mpr ⟨l,hl,by
      simpa [litSat,value] using he⟩
    rw [sat]
    rfl
  exact (equivalent_reduce_perm (BooleanPolynomial.fits_clause_false n c)
    (by intro t ht; simp at ht) e).eq_nil

theorem not_taut_tail {l : Literal} {c : Clause} (h : taut (l::c)=false) : taut c=false := by
  cases e : taut c
  · rfl
  · obtain ⟨k,hk,he⟩ := List.any_eq_true.mp e
    have hc : taut (l::c)=true := List.any_eq_true.mpr ⟨k,by simp [hk],by
      obtain ⟨u,hu,ui,us⟩ := (VariableElimination.has_exact _ _ _).mp he
      exact (VariableElimination.has_exact _ _ _).mpr ⟨u,by simp [hu],ui,us⟩⟩
    rw [h] at hc
    contradiction

theorem absent_index_of_not_mem {l : Literal} {c : Clause}
    (h : taut (l::c)=false) (abs : l∉c) : ∀ k∈c,k.index≠l.index := by
  intro k hk e
  have opp : k.positive= !l.positive := by
    cases hp : l.positive <;> cases kp : k.positive <;> simp_all
    all_goals exact False.elim (abs (by
      have same : k=l := by cases k; cases l; simp_all
      exact same ▸ hk))
  have yes : VariableElimination.has l.index (!l.positive) (l::c)=true :=
    (VariableElimination.has_exact _ _ _).mpr ⟨k,by simp [hk],e,opp⟩
  have bad : taut (l::c)=true := List.any_eq_true.mpr ⟨l,by simp,yes⟩
  rw [h] at bad
  contradiction

theorem clause_sat_set_absent {a : Bits} {c : Clause} {i : Nat} (b : Bool)
    (abs : ∀ l∈c,l.index≠i) : clauseSat (a.set i b) c=clauseSat a c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have ne := Ne.symm (abs l (by simp))
    have v := set_other (a := a) ne b
    change value (a.set i b) l.index=value a l.index at v
    change (litSat (a.set i b) l || clauseSat (a.set i b) ls)=_
    have tail := ih (fun k hk => abs k (by simp [hk]))
    change ((value (a.set i b) l.index==l.positive) || clauseSat (a.set i b) ls)=
      ((value a l.index==l.positive) || clauseSat a ls)
    rw [v,tail]

theorem restrict_fits {n : Nat} {p : Poly} (fit : BooleanPolynomial.Fits n p) (i : Nat) (b : Bool) :
    BooleanPolynomial.Fits n (restrictPoly i b p) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact List.length_set.trans (fit u (List.mem_filter.mp hu).1)

theorem restriction_length (i : Nat) (b : Bool) (p : Poly) : (restrictPoly i b p).length≤p.length := by
  simp only [restrictPoly,List.length_map]
  exact List.length_filter_le _ _

/-- For a non-tautological clause, every suffix has at most as many
reduced monomials as the full clause. A missing head variable is
fixed to its falsifying Boolean value; the restriction does not
increase the number of explicit terms. Duplicates change nothing. -/
theorem clause_tail_reduced_length {n : Nat} {l : Literal} {c : Clause}
    (bd : ∀ k∈l::c,k.index<n) (ht : taut (l::c)=false) :
    (reduce (clauseFalse n c)).length≤(reduce (clauseFalse n (l::c))).length := by
  let p := clauseFalse n (l::c)
  let q := clauseFalse n c
  have pf := BooleanPolynomial.fits_clause_false n (l::c)
  have qf := BooleanPolynomial.fits_clause_false n c
  have tb : ∀ k∈c,k.index<n := fun k hk => bd k (by simp [hk])
  by_cases hm : l∈c
  · have eq : Equivalent n p q := by
      intro a al
      rw [clause_odd_eval al bd,clause_odd_eval al tb]
      change (!(litSat a l || clauseSat a c))= !clauseSat a c
      cases h : litSat a l
      · rfl
      · have t : clauseSat a c=true := List.any_eq_true.mpr ⟨l,hm,h⟩
        rw [t]
        rfl
    exact Nat.le_of_eq (equivalent_reduce_perm pf qf eq).length_eq.symm
  · have abs := absent_index_of_not_mem ht hm
    let r := restrictPoly l.index (!l.positive) (reduce p)
    have rf : BooleanPolynomial.Fits n r := restrict_fits (fits_reduce pf) _ _
    have eq : Equivalent n r q := by
      intro a al
      have il := bd l (by simp)
      change odd (eval a (restrictPoly l.index (!l.positive) (reduce p)))=_
      rw [eval_restrict (fits_reduce pf) al il,odd_reduce,
        clause_odd_eval (List.length_set.trans al) bd,clause_odd_eval al tb]
      have pv : value (a.set l.index (!l.positive)) l.index= !l.positive :=
        set_value (by omega) _
      have head : litSat (a.set l.index (!l.positive)) l=false := by
        change (value (a.set l.index (!l.positive)) l.index==l.positive)=false
        rw [pv]
        cases l.positive <;> rfl
      change (!(litSat (a.set l.index (!l.positive)) l || clauseSat (a.set l.index (!l.positive)) c))=_
      rw [head,clause_sat_set_absent _ abs]
      rfl
    have len := (equivalent_reduce_perm rf qf eq).length_eq
    change (reduce r).length=(reduce q).length at len
    have rlen := BooleanPolynomial.Calculus.Closure.reduction_length_le r
    have slen : r.length≤(reduce p).length := restriction_length _ _ _
    change (reduce q).length≤(reduce p).length
    omega

theorem reduce_row_gate_mono_both {n a b c d : Nat} (h : a≤c) (k : b≤d) :
    reduceRowGateCost n a b≤reduceRowGateCost n c d := by
  have x := Nat.mul_le_mul_left (n+2) k
  have y := word_gate_bound_mono h
  have z := word_gate_bound_mono k
  unfold reduceRowGateCost
  omega

theorem sum_equality_gate_mono {n a b c x y z : Nat} (h : a≤x) (k : b≤y) (l : c≤z) :
    sumEqualityGateCost n a b c≤sumEqualityGateCost n x y z := by
  have g := add_gate_cost_mono (n := n) (Nat.add_le_add h k) l
  unfold sumEqualityGateCost
  omega

theorem sum_equality_proof_mono {n a b c x y z : Nat} (h : a≤x) (k : b≤y) (l : c≤z) :
    sumEqualityProofCost n a b c≤sumEqualityProofCost n x y z := by
  have g := concat_equality_cost_mono h k
  have f := polynomial_compare_cost_mono (L := n) (Nat.add_le_add h k) l
  unfold sumEqualityProofCost
  omega

theorem raw_var_equality_mono {n r s : Nat} (h : r≤s) :
    rawVarEqualityCost n r≤rawVarEqualityCost n s := by
  have g := replace_cost_mono (K := variableFactorCost n) h
  have f := dist_equality_cost_mono h
  unfold rawVarEqualityCost
  omega

theorem variable_equality_gate_mono {n r s a b : Nat} (h : r≤a) (k : s≤b) :
    variableEqualityGateCost n r s≤variableEqualityGateCost n a b :=
  Nat.add_le_add (raw_var_gate_mono h) (reduce_row_gate_mono_both h k)

theorem variable_equality_proof_mono {n r s a b : Nat} (h : r≤a) (k : s≤b) :
    variableEqualityProofCost n r s≤variableEqualityProofCost n a b := by
  have g := raw_var_equality_mono (n := n) h
  have f := polynomial_compare_cost_mono (L := n) h k
  unfold variableEqualityProofCost
  omega

theorem complement_equality_gate_mono {n r s a b : Nat} (h : r≤a) (k : s≤b) :
    complementEqualityGateCost n r s≤complementEqualityGateCost n a b := by
  have g := raw_var_gate_mono (n := n) h
  have f := sum_equality_gate_mono (n := n) h h k
  unfold complementEqualityGateCost
  omega

theorem complement_equality_proof_mono {n r s a b : Nat} (h : r≤a) (k : s≤b) :
    complementEqualityProofCost n r s≤complementEqualityProofCost n a b := by
  have g := raw_var_equality_mono (n := n) h
  have f := sum_equality_proof_mono (n := n) h h k
  unfold complementEqualityProofCost
  omega

theorem literal_reduced_length (n : Nat) (l : Literal) (p : Poly) :
    (reduce (mul p (literalFalse n l))).length≤2*p.length := by
  have raw := BooleanPolynomial.Calculus.Closure.reduction_length_le (mul p (literalFalse n l))
  cases l with
  | mk i b =>
    cases b
    · change (reduce (rawVarProduct n i p)).length≤_
      change (reduce (rawVarProduct n i p)).length≤(rawVarProduct n i p).length at raw
      rw [raw_var_length] at raw
      omega
    · change (reduce (rawComplementProduct n i p)).length≤_
      change (reduce (rawComplementProduct n i p)).length≤(rawComplementProduct n i p).length at raw
      rw [raw_complement_length] at raw
      exact raw

def clauseStepUniformGate (n R : Nat) : Nat :=
  variableEqualityGateCost n R (2*R)+complementEqualityGateCost n R (2*R)+reduceRowGateCost n (2*R) R

def clauseStepUniformProof (n R : Nat) : Nat :=
  variableEqualityProofCost n R (2*R)+complementEqualityProofCost n R (2*R)+
    polynomialCompareCost n (2*R) R+literalWireCost+binaryRuleCost+2*transCost

theorem clause_step_uniform_gate {n R : Nat} {l : Literal} {c : Clause}
    (p : (reduce (clauseFalse n c)).length≤R) (r : (reduce (clauseFalse n (l::c))).length≤R) :
    clauseStepGateCost n l c≤clauseStepUniformGate n R := by
  have q := literal_reduced_length n l (reduce (clauseFalse n c))
  have b : (reduce (mul (reduce (clauseFalse n c)) (literalFalse n l))).length≤2*R := by omega
  have g := reduce_row_gate_mono_both (n := n) b r
  have v := variable_equality_gate_mono (n := n) p b
  have w := complement_equality_gate_mono (n := n) p b
  have le : literalEqualityGateCost n l (reduce (clauseFalse n c))≤
      variableEqualityGateCost n R (2*R)+complementEqualityGateCost n R (2*R) := by
    unfold literalEqualityGateCost
    split
    · exact Nat.le_trans w (Nat.le_add_left _ _)
    · exact Nat.le_trans v (Nat.le_add_right _ _)
  exact Nat.add_le_add le g

theorem clause_step_uniform_proof {n R : Nat} {l : Literal} {c : Clause}
    (p : (reduce (clauseFalse n c)).length≤R) (r : (reduce (clauseFalse n (l::c))).length≤R) :
    clauseStepProofCost n l c≤clauseStepUniformProof n R := by
  have q := literal_reduced_length n l (reduce (clauseFalse n c))
  have b : (reduce (mul (reduce (clauseFalse n c)) (literalFalse n l))).length≤2*R := by omega
  have g := polynomial_compare_cost_mono (L := n) b r
  have v := variable_equality_proof_mono (n := n) p b
  have w := complement_equality_proof_mono (n := n) p b
  have le : literalEqualityProofCost n l (reduce (clauseFalse n c))≤
      variableEqualityProofCost n R (2*R)+complementEqualityProofCost n R (2*R) := by
    unfold literalEqualityProofCost
    split
    · exact Nat.le_trans w (Nat.le_add_left _ _)
    · exact Nat.le_trans v (Nat.le_add_right _ _)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add le g) _) _) _

theorem allocated_taut_input {db : Formula} {n fresh : Nat} {c : Clause}
    (le : n≤fresh) (bd : ∀ l∈c,l.index<n) (ht : taut c=true) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
      WellFormed fresh gs ∧ gs.length≤1 ∧ w.Earlier (fresh+gs.length) ∧
      w.Proved (db++constraints fresh gs) n (reduce (clauseFalse n c)) := by
  rw [taut_clause_reduce_empty bd ht]
  have fit : BooleanPolynomial.Fits n [] := by intro t ht; simp at ht
  let gs := rowGates fresh []
  let w := allocatedRow fresh []
  have cov : w.Covered (db++constraints fresh gs) n [] :=
    allocated_row_covered fit (fun f hf => List.mem_append_right _ hf)
  refine ⟨gs,w,row_gates_wf le fit,?_,allocated_row_earlier _ _,⟨cov,?_⟩⟩
  · have h := row_gates_length (start := fresh) fit
    simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using h
  · exact cov.2.2.1

end PvsNP.CNF.ResolutionProof
