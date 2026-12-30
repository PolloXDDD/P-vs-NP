import PvsNP.BooleanWeighted

/-! A single integer point modulo an odd modulus recovers the exact
unweighted count. The modulus is exponentially large as a number,
but its binary representation is linear in the number of variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable
open DecisionDiagram.Branching.CoverTable.Signed
  (indicator total total_congr total_nonneg total_positive modelCount)

def countScale (n : Nat) : Int := 2^n
def countModulus (n : Nat) : Int := 2*countScale n+1
def countPoint (n : Nat) : Int := countScale n+1

theorem scale_pos (n : Nat) : 0<countScale n := Int.pow_pos (by decide)
theorem modulus_pos (n : Nat) : 0<countModulus n := by
  have h := scale_pos n
  unfold countModulus
  omega

theorem modulus_gt_scale (n : Nat) : countScale n<countModulus n := by
  have h := scale_pos n
  unfold countModulus
  omega

def Congruent (m a b : Int) : Prop := a%m=b%m

theorem congr_add {m a b c d : Int} (h : Congruent m a b)
    (k : Congruent m c d) : Congruent m (a+c) (b+d) := by
  unfold Congruent at *
  rw [Int.add_emod a c,Int.add_emod b d,h,k]

theorem congr_sub {m a b c d : Int} (h : Congruent m a b)
    (k : Congruent m c d) : Congruent m (a-c) (b-d) := by
  unfold Congruent at *
  rw [Int.sub_emod a c,Int.sub_emod b d,h,k]

theorem congr_mul {m a b c d : Int} (h : Congruent m a b)
    (k : Congruent m c d) : Congruent m (a*c) (b*d) := by
  unfold Congruent at *
  rw [Int.mul_emod a c,Int.mul_emod b d,h,k]

theorem count_point_true (n : Nat) :
    Congruent (countModulus n) (2*countPoint n) 1 := by
  unfold Congruent
  have e : 2*countPoint n=1+countModulus n*1 := by
    unfold countPoint countModulus
    omega
  rw [e,Int.add_mul_emod_self_left]

theorem count_point_false (n : Nat) :
    Congruent (countModulus n) (2*(1-countPoint n)) 1 := by
  unfold Congruent
  have e : 2*(1-countPoint n)=1+countModulus n*(-1) := by
    unfold countPoint countModulus
    omega
  rw [e,Int.add_mul_emod_self_left]

/-- The interpolation/count congruence is independent of any SAT-specific
property. Both formal branch weights become the same after scaling. -/
theorem scale_interpolate {m x : Int}
    (lo : Congruent m (2*(1-x)) 1) (hi : Congruent m (2*x) 1)
    (k : Nat) (f : Bits → Int) :
    Congruent m (countScale k*interpolate (List.replicate k x) f)
      (total k f) := by
  induction k generalizing f with
  | zero => simp [countScale,interpolate,total,Congruent]
  | succ k ih =>
    simp only [List.replicate_succ,interpolate,total]
    have e : countScale (k+1)=2*countScale k := by
      simp [countScale,Int.pow_succ,Int.mul_comm]
    rw [e,Int.mul_add]
    have l := congr_mul lo (ih (fun w => f (false::w)))
    have r := congr_mul hi (ih (fun w => f (true::w)))
    have eq1 : 2*countScale k*((1-x)*interpolate (List.replicate k x) (fun w => f (false::w)))=
      (2*(1-x))*(countScale k*interpolate (List.replicate k x) (fun w => f (false::w))) := by ac_rfl
    have eq2 : 2*countScale k*(x*interpolate (List.replicate k x) (fun w => f (true::w)))=
      (2*x)*(countScale k*interpolate (List.replicate k x) (fun w => f (true::w))) := by ac_rfl
    rw [eq1,eq2]
    simpa only [Int.one_mul] using congr_add l r

theorem total_indicator_bound (n : Nat) (f : Bits → Bool) :
    total n (fun w => indicator (f w))≤countScale n := by
  induction n generalizing f with
  | zero => cases h : f [] <;> simp [total,indicator,countScale,h]
  | succ n ih =>
    have lo := ih (fun w => f (false::w))
    have hi := ih (fun w => f (true::w))
    simp only [total,countScale,Int.pow_succ] at *
    omega

def cubeCount (n : Nat) (f : Formula) : Int :=
  total n (fun w => indicator (formulaSat w f))

theorem cubeCount_nonneg (n : Nat) (f : Formula) : 0≤cubeCount n f :=
  total_nonneg n _

theorem cubeCount_lt_modulus (n : Nat) (f : Formula) : cubeCount n f<countModulus n :=
  Int.lt_of_le_of_lt (total_indicator_bound n _) (modulus_gt_scale n)

theorem cubeCount_sat {n : Nat} {f : Formula} (h : Bounded n f) :
    0<cubeCount n f ↔ Satisfiable f :=
  (total_positive n _).trans (bounded_sat h).symm

theorem recover_interpolation (n : Nat) (f : Bits → Bool) :
    (countScale n*interpolate (List.replicate n (countPoint n))
      (fun w => indicator (f w)))%countModulus n=
      total n (fun w => indicator (f w)) := by
  have e := scale_interpolate (count_point_false n) (count_point_true n) n
    (fun w => indicator (f w))
  unfold Congruent at e
  rw [e,Int.emod_eq_of_lt (total_nonneg n _)
    (Int.lt_of_le_of_lt (total_indicator_bound n _) (modulus_gt_scale n))]

theorem recover_extension {n : Nat} {f : Formula} (h : Bounded n f) :
    (countScale n*evalAt (List.replicate n (countPoint n))
      (cnfPoly n f))%countModulus n=cubeCount n f := by
  have e := cnf_extension (List.replicate n (countPoint n)) f (by simpa using h)
  simp only [List.length_replicate] at e
  rw [e,recover_interpolation]
  rfl

theorem recover_weighted (n : Nat) (f : Formula) (h : Bounded n f) :
    (countScale n*weightedSigned f.length (compile f (List.range n))
      (List.replicate n (countPoint n)))%countModulus n=cubeCount n f := by
  have e := weighted_cnf_extension (List.replicate n (countPoint n)) f (by simpa using h)
  simp only [List.length_replicate] at e
  rw [e,recover_extension h]

theorem cubeCount_modelCount {n : Nat} {f : Formula} (h : Bounded n f) :
    cubeCount n f=modelCount f.length (compile f (List.range n)) := by
  unfold cubeCount modelCount
  simp only [compile,List.length_map,List.length_range]
  apply total_congr
  intro w len
  rw [←accepts_range h len]
  rfl

end PvsNP.CNF.BooleanPolynomial
