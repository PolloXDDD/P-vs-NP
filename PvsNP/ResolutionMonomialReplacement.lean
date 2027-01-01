import PvsNP.ResolutionFactorReplacement

/-! Compare monomial products by their canonical variable supports,
although their actual output wires are different. These equality
proofs can be collected to replace factors of an XOR accumulator.
The comparison is of explicit algebraic words, not arbitrary
Boolean circuit equivalence. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints WellFormed)

theorem normalize_cost_mono {a b : Nat} (h : a≤b) : normalizeCost a≤normalizeCost b := by
  have p : a^2≤b^2 := Nat.pow_le_pow_left h 2
  unfold normalizeCost
  apply Nat.mul_le_mul
  · exact Nat.add_le_add_right (block_move_cost_mono h) _
  · omega

theorem compare_cost_mono {a b L M : Nat} (ha : a≤L) (hb : b≤M) :
    compareCost a b≤compareCost L M := by
  have h1 := normalize_cost_mono ha
  have h2 := normalize_cost_mono hb
  have h3 := Nat.mul_le_mul_left binaryRuleCost ha
  unfold compareCost
  omega

structure MonomialPlan where
  start : Nat
  factors : List Nat
  states : List (List Nat)

def MonomialPlan.output (m : MonomialPlan) : Nat := blockOutput m.start m.factors

def MonomialPlan.support (m : MonomialPlan) : List Nat := normalizeFactors false m.factors

def MonomialPlan.gates (m : MonomialPlan) : List PvsNP.CircuitCNF.Gate :=
  planGates false m.start (m.factors::m.states)

def MonomialPlan.Valid (db : Formula) (L : Nat) (m : MonomialPlan) : Prop :=
  m.factors.length≤L ∧
  MovePlan false m.factors m.states m.support ∧
  m.states.length≤m.factors.length^2+m.factors.length ∧
  (∀ c∈constraints m.start m.gates,c∈db)

theorem MonomialPlan.compare {db : Formula} {L : Nat} {x y : MonomialPlan}
    (lx : x.Valid db L) (ly : y.Valid db L) (eq : x.support=y.support) :
    EqProof db x.output y.output (compareCost L L) := by
  obtain ⟨xl,xp,xc,xi⟩ := lx
  obtain ⟨yl,yp,yc,yi⟩ := ly
  rw [← eq] at yp
  have h := compare_plans xp yp xc yc (move_plan_length xp) xi yi
  exact eq_proof_weaken h (compare_cost_mono xl yl)

def MonomialMatch (db : Formula) (L : Nat) (x y : MonomialPlan) : Prop :=
  x.Valid db L ∧ y.Valid db L ∧ x.support=y.support

def MonomialPairs (db : Formula) (L : Nat) : List MonomialPlan→List MonomialPlan→Prop
  | [],[] => True
  | x::xs,y::ys => MonomialMatch db L x y ∧ MonomialPairs db L xs ys
  | _,_ => False

def monomialOutputs (xs : List MonomialPlan) : List Nat := xs.map MonomialPlan.output

theorem monomial_pairs_proved {db : Formula} {L : Nat} {xs ys : List MonomialPlan}
    (h : MonomialPairs db L xs ys) :
    FactorPairs (fun a b => EqProof db a b (compareCost L L))
      (monomialOutputs xs) (monomialOutputs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons x xs ih =>
    cases ys with
    | nil => exact h
    | cons y ys =>
      exact ⟨MonomialPlan.compare h.1.1 h.1.2.1 h.1.2.2,ih h.2⟩

/-- Different named monomial factors can be replaced by their
explicitly assigned representatives of identical normalized support.
All the original and representative monomials must have actual
valid allocated AND definitions in the database. -/
theorem monomial_replacement {db : Formula} {L u v : Nat}
    {xs ys : List MonomialPlan}
    (pairs : MonomialPairs db L xs ys)
    (left : BlockRows db true u (monomialOutputs xs))
    (right : BlockRows db true v (monomialOutputs ys)) :
    EqProof db (blockOutput u (monomialOutputs xs)) (blockOutput v (monomialOutputs ys))
      (replaceCost (compareCost L L) xs.length) := by
  simpa only [monomialOutputs,List.length_map] using
    block_replace_proof left right (monomial_pairs_proved pairs)

/-- Cancellation of distinct actual monomial wires is justified by
their common representative, not by comparing their numeric labels. -/
theorem monomial_replacement_zero {db : Formula} {L u v : Nat}
    {xs reps : List MonomialPlan} {states : List (List Nat)}
    (pairs : MonomialPairs db L xs reps)
    (left : BlockRows db true u (monomialOutputs xs))
    (plan : MovePlan true (monomialOutputs reps) states
      (normalizeFactors true (monomialOutputs reps)))
    (count : states.length≤reps.length^2+reps.length)
    (zero : normalizeFactors true (monomialOutputs reps)=[])
    (inc : ∀ c∈constraints v (planGates true v (monomialOutputs reps::states)),c∈db) :
    PinProof db (blockOutput u (monomialOutputs xs)) false
      (replaceCost (compareCost L L) xs.length+normalizeCost xs.length+transCost+localSteps 3 2) := by
  have bound : states.length≤(monomialOutputs reps).length^2+(monomialOutputs reps).length := by
    simpa only [monomialOutputs,List.length_map] using count
  simpa only [monomialOutputs,List.length_map] using
    replacement_cancels left (monomial_pairs_proved pairs) plan bound zero inc

def polynomialCompareCost (L n m : Nat) : Nat :=
  replaceCost (compareCost L L) n+replaceCost (compareCost L L) m+
    compareCost n m+2*transCost

/-- Two explicit XORs of AND products, with independently allocated
monomial wires, can be compared via representative lists. A literal
canonical equality of representative output indices is sufficient,
provided every occurrence is connected by the actual numbered
monomial proof. This theorem charges every replacement and both
normalizations. -/
theorem compare_monomial_sums {db : Formula} {L u v a b : Nat}
    {xs ys xr yr : List MonomialPlan} {ps qs : List (List Nat)}
    (lx : MonomialPairs db L xs xr) (ly : MonomialPairs db L ys yr)
    (lb : BlockRows db true u (monomialOutputs xs))
    (rb : BlockRows db true v (monomialOutputs ys))
    (lp : MovePlan true (monomialOutputs xr) ps (normalizeFactors true (monomialOutputs xr)))
    (rp : MovePlan true (monomialOutputs yr) qs (normalizeFactors true (monomialOutputs yr)))
    (lc : ps.length≤xr.length^2+xr.length)
    (rc : qs.length≤yr.length^2+yr.length)
    (eq : normalizeFactors true (monomialOutputs xr)=normalizeFactors true (monomialOutputs yr))
    (li : ∀ c∈constraints a (planGates true a (monomialOutputs xr::ps)),c∈db)
    (ri : ∀ c∈constraints b (planGates true b (monomialOutputs yr::qs)),c∈db) :
    EqProof db (blockOutput u (monomialOutputs xs)) (blockOutput v (monomialOutputs ys))
      (polynomialCompareCost L xs.length ys.length) := by
  have la : BlockRows db true a (monomialOutputs xr) := block_rows (fun c hc =>
    li c (by rw [plan_constraints_cons]; exact List.mem_append_left _ hc))
  have ra : BlockRows db true b (monomialOutputs yr) := block_rows (fun c hc =>
    ri c (by rw [plan_constraints_cons]; exact List.mem_append_left _ hc))
  have lproof := monomial_replacement lx lb la
  have rproof := monomial_replacement ly rb ra
  have lc' : ps.length≤(monomialOutputs xr).length^2+(monomialOutputs xr).length := by
    simpa only [monomialOutputs,List.length_map] using lc
  have rc' : qs.length≤(monomialOutputs yr).length^2+(monomialOutputs yr).length := by
    simpa only [monomialOutputs,List.length_map] using rc
  rw [← eq] at rp
  have mid := compare_plans lp rp lc' rc' (move_plan_length lp) li ri
  have le1 := factor_pairs_length (monomial_pairs_proved lx)
  have le2 := factor_pairs_length (monomial_pairs_proved ly)
  simp only [monomialOutputs,List.length_map] at le1 le2
  have proof := eq_proof_trans (eq_proof_trans lproof mid) (eq_proof_symm rproof)
  simp only [monomialOutputs,List.length_map,← le1,← le2] at proof
  apply eq_proof_weaken proof
  unfold polynomialCompareCost
  omega

end PvsNP.CNF.ResolutionProof
