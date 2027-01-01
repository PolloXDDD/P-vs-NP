import PvsNP.BooleanPCLinearRadius

/-! Uniform linear lower bound and its consequence for the
explicit dense coefficient representation of the closure
detector. No statement about unrestricted decision procedures
or even the size of sparse PC proofs is asserted here. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (words words_length words_nodup word_length nodup_map_inj)

def degreeFloor (n : Nat) : Nat := n/(4*radiusConstant)

theorem degree_floor_le (n : Nat) : degreeFloor n≤n := Nat.div_le_self .. 

/-- A single formula works simultaneously for every degree below
the indicated linear floor. -/
theorem width_three_linear_family {n : Nat} (nlarge : 4*radiusConstant≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧
      (∀ d, d<degreeFloor n → ∀ ss,Calculus.verify n d f ss=false) ∧
      (∀ d, d<degreeFloor n → detect n d f=false) := by
  let r := n/radiusConstant
  have n7 : 7≤n := Nat.le_trans (by decide) nlarge
  have rp : 0<r := Nat.div_pos (Nat.le_trans (by decide) nlarge) radius_constant_pos
  obtain ⟨f,bd,width,len,unsat,ex⟩ := expanding_unsat_linear_radius n7 (Nat.mul_div_le n radiusConstant)
  have cap (d : Nat) (lt : d<degreeFloor n) : 2*2*(d+1)≤1*r := by
    have a : d+1≤degreeFloor n := by omega
    have b : (d+1)*(4*radiusConstant)≤n :=
      (Nat.le_div_iff_mul_le (by decide : 0<4*radiusConstant)).mp a
    have c : (4*(d+1))*radiusConstant≤n := by
      rw [show 4*(d+1)*radiusConstant=(d+1)*(4*radiusConstant) by ac_rfl]
      exact b
    have e := (Nat.le_div_iff_mul_le radius_constant_pos).mpr c
    simpa [r] using e
  exact ⟨f,bd,width,len,unsat,
    fun d lt ss => expansion_no_refutation ex (by decide) rp (cap d lt) ss,
    fun d lt => expansion_detect_false ex (by decide) rp (cap d lt)⟩

theorem weight_append_bits (s t : Bits) : weight (s++t)=weight s+weight t := by
  induction s with
  | nil => simp [weight]
  | cons b s ih => simp [weight,ih,Nat.add_assoc]

/-- The explicit monomial basis contains all masks on the first l
coordinates whenever l≤n,d. -/
theorem basis_exponential_lower {n d l : Nat} (ln : l≤n) (ld : l≤d) :
    2^l≤(basis n d).length := by
  let padded := (words l).map fun s => s++List.replicate (n-l) false
  have nd : padded.Nodup :=
    nodup_map_inj (words_nodup l) _ (fun _ _ eq => List.append_cancel_right eq)
  have sub : padded⊆basis n d := by
    intro t ht
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp ht
    have sl := word_length sm
    apply (mem_basis n d _).mpr
    constructor
    · simp [sl,Nat.add_sub_of_le ln]
    · rw [weight_append_bits,weight_zero,Nat.add_zero]
      exact Nat.le_trans (by simpa [sl] using weight_le s) ld
  have e := nd.length_le_of_subset sub
  simpa [padded,words_length] using e

/-- On these instances any successful degree cap has an explicit
constant-row coefficient vector of exponential length in the
linear lower-bound parameter. This is a structural footprint
of the implemented dense representation, not a runtime theorem. -/
theorem width_three_dense_barrier {n : Nat} (nlarge : 4*radiusConstant≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ detect n n f=true ∧
      (∀ d, detect n d f=true →
        2^(degreeFloor n)≤(coefficients (basis n d) (constant n 1)).length) := by
  obtain ⟨f,bd,width,len,unsat,_,barrier⟩ := width_three_linear_family nlarge
  refine ⟨f,bd,width,len,unsat,(detect_full bd).mpr unsat,?_⟩
  intro d ok
  have le : degreeFloor n≤d := by
    apply Nat.le_of_not_gt
    intro lt
    have e := barrier d lt
    rw [ok] at e
    contradiction
  rw [coefficient_length]
  exact basis_exponential_lower (degree_floor_le n) le

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
