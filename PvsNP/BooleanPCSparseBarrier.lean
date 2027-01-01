import PvsNP.BooleanPCSizeDegree

/-! Exponential sparse monomial-size lower bound for the actual
numbered square-free polynomial-calculus checker. This does not
bound the running time of arbitrary SAT algorithms. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

theorem power_first_two_general (x y l : Nat) :
    x^(l+1)+(l+1)*y*x^l≤(x+y)^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e := Nat.mul_le_mul_right (x+y) ih
    rw [←Nat.pow_succ _ (l+1)] at e
    change (x^(l+1)+(l+1)*y*x^l)*(x+y)≤(x+y)^(l+1+1) at e
    change x^(l+1+1)+(l+1+1)*y*x^(l+1)≤(x+y)^(l+1+1)
    let A := x^(l+1)
    let B := (l+1)*y*x^l
    have ax : A*x=x^(l+1+1) := (Nat.pow_succ _ _).symm
    have bx : B*x=(l+1)*y*A := by
      dsimp [A,B]
      rw [Nat.mul_assoc,←Nat.pow_succ]
    have ay : A*y=y*A := Nat.mul_comm _ _
    have coeff : (l+1+1)*y*A=(l+1)*y*A+y*A := by
      rw [Nat.add_mul (l+1) 1 y,Nat.one_mul,Nat.add_mul]
    change (A+B)*(x+y)≤_ at e
    rw [Nat.mul_add (A+B) x y,Nat.add_mul A B x,Nat.add_mul A B y,ax,bx,ay] at e
    change x^(l+1+1)+(l+1+1)*y*A≤_
    rw [coeff]
    omega

theorem half_power {n k L : Nat} (kn : k≤n) (Lp : 0<L) (cover : n≤L*k) :
    2*(n-k)^L≤n^L := by
  obtain ⟨l,rfl⟩ : ∃ l,L=l+1 := ⟨L-1,by omega⟩
  have e := power_first_two_general (n-k) k l
  rw [Nat.sub_add_cancel kn] at e
  have le : n-k≤(l+1)*k := by omega
  have mul := Nat.mul_le_mul_right ((n-k)^l) le
  rw [Nat.mul_comm (n-k) ((n-k)^l),←Nat.pow_succ] at mul
  change (n-k)^(l+1)≤(l+1)*k*(n-k)^l at mul
  omega

theorem resource_of_size {n k L q S : Nat} (np : 0<n)
    (half : 2*(n-k)^L≤n^L) (small : S<2^q) :
    S*(n-k)^(L*q)<n^(L*q) := by
  have p := Nat.pow_le_pow_left half q
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at p
  by_cases z : (n-k)^(L*q)=0
  · rw [z,Nat.mul_zero]
    exact Nat.pow_pos np
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (by omega)) p

theorem size_degree_tradeoff {n b d L q : Nat} {inputs rows : List Poly}
    (bn : b+1≤n) (Lp : 0<L) (cover : n≤L*(b+1))
    (trace : RefutingTrace n d inputs rows)
    (premises : ∀ p∈inputs,degreeOK n b p=true)
    (small : sparseSize rows<2^q) :
    Derivable n (b+L*q) inputs (constant n 1) := by
  have half := half_power bn Lp cover
  have less := Nat.lt_of_le_of_lt (high_count_le_size (b+1) rows) small
  exact size_degree_resource bn trace premises (resource_of_size (by omega) half less)

def sparseScale : Nat := 8*radiusConstant
def sparseBase (n : Nat) : Nat := n/sparseScale
def sparseExponent (n : Nat) : Nat := (sparseBase n-1)/sparseScale

theorem sparse_scale_pos : 0<sparseScale := by decide

theorem scope_width_three {f : Formula} (width : ∀ c∈f,c.length=3) :
    ∀ c∈f,(InterfaceTable.clauseScope c).length≤3 := by
  intro c hc
  have e := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset (fun x hx => List.mem_eraseDups.mp hx)
  simpa [InterfaceTable.clauseScope,width c hc] using e

theorem polynomial_inputs_cap {n b : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤b) :
    ∀ p∈polynomialInputs n f,degreeOK n b p=true := by
  intro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact initial_cap bd _ (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true (scope c hc)⟩,rfl⟩)

theorem sparse_parameters {n : Nat} (large : 3*sparseScale≤n) :
    3≤sparseBase n ∧ sparseBase n+1≤n ∧
      n≤sparseScale*(sparseBase n+1) ∧
      sparseBase n+sparseScale*sparseExponent n<degreeFloor n := by
  let b := sparseBase n
  have b3 : 3≤b := (Nat.le_div_iff_mul_le sparse_scale_pos).mpr (by
    simpa [Nat.mul_comm] using large)
  have mul : sparseScale*b≤n := Nat.mul_div_le n sparseScale
  have scale2 : 2≤sparseScale := by decide
  have smaller := Nat.mul_le_mul_right b scale2
  have bn : b+1≤n := by omega
  have cover : n≤sparseScale*(b+1) := by
    have h := Nat.mod_lt n sparse_scale_pos
    have eq := Nat.mod_add_div n sparseScale
    change sparseScale*(n/sparseScale)≤n at mul
    change n≤sparseScale*(n/sparseScale+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have t : sparseScale*sparseExponent n≤b-1 := Nat.mul_div_le (b-1) sparseScale
  have two : 2*b≤degreeFloor n := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4*radiusConstant)).mpr
    have e : (2*b)*(4*radiusConstant)=sparseScale*b := by
      unfold sparseScale
      rw [show 8=2*4 by decide]
      ac_rfl
    rw [e]
    exact mul
  exact ⟨b3,bn,cover,by omega⟩

/-- A single width-three UNSAT formula at every sufficiently large
ambient dimension requires exponentially many stored monomial
occurrences in any accepted numbered refutation, even at full degree. -/
theorem width_three_sparse_barrier {n : Nat} (large : 3*sparseScale≤n) :
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ detect n n f=true ∧
      (∀ d ss rows,Calculus.verify n d f ss=true → replay n d f ss []=some rows →
        2^(sparseExponent n)≤sparseSize rows) := by
  have big : 4*radiusConstant≤n := Nat.le_trans (by decide) large
  obtain ⟨f,bd,width,len,unsat,_,barrier⟩ := width_three_linear_family big
  obtain ⟨b3,bn,cover,under⟩ := sparse_parameters large
  have scope := scope_width_three width
  have inputcap := polynomial_inputs_cap bd (fun c hc => Nat.le_trans (scope c hc) b3)
  refine ⟨f,bd,width,len,unsat,(detect_full bd).mpr unsat,?_⟩
  intro d ss rows ok run
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨out,replayOut,trace⟩ := checked_refuting_trace ok
  have same := Option.some.inj (run.symm.trans replayOut)
  subst out
  have ref := size_degree_tradeoff bn sparse_scale_pos cover trace inputcap small
  have detected := derivable_refutation_detect bd (fun c hc => Nat.le_trans (scope c hc) (by omega)) ref
  rw [barrier _ under] at detected
  contradiction

/-- A concrete linear parameterization makes the exponential growth
explicit without asymptotic notation or rounding assumptions. -/
def sparseFamilyDimension (q : Nat) : Nat := sparseScale*(sparseScale*q+1)

theorem sparse_family_exponent (q : Nat) :
    sparseExponent (sparseFamilyDimension q)=q := by
  unfold sparseExponent sparseBase sparseFamilyDimension
  rw [Nat.mul_div_cancel_left _ sparse_scale_pos,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ sparse_scale_pos]

theorem width_three_parameterized_sparse_barrier {q : Nat} (qp : 0<q) :
    let n := sparseFamilyDimension q
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ detect n n f=true ∧
      (∀ d ss rows,Calculus.verify n d f ss=true → replay n d f ss []=some rows →
        2^q≤sparseSize rows) := by
  have three : 3≤sparseScale*q+1 := by
    have le := Nat.mul_le_mul_left sparseScale (show 1≤q by omega)
    have two : 2≤sparseScale := by decide
    simp at le
    omega
  have large : 3*sparseScale≤sparseFamilyDimension q := by
    rw [Nat.mul_comm 3 sparseScale]
    exact Nat.mul_le_mul_left _ three
  have h := width_three_sparse_barrier large
  rw [sparse_family_exponent] at h
  exact h

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
