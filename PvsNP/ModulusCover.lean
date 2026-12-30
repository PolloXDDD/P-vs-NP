import PvsNP.SignedGroupModular
import Init.Data.Nat.Lcm

/-! A deterministic family of small moduli suffices to detect every
positive count up to 2^n. The lower bound on the least common multiple
is elementary: an integer finite difference of reciprocal values
cannot be smaller than one when it is positive. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.ModulusCover

def intervalProduct (a : Int) : Nat → Int
  | 0 => a
  | k+1 => a*intervalProduct (a+2) k

def scaledFactorial : Nat → Int
  | 0 => 1
  | k+1 => scaledFactorial k*(2*((↑k : Int)+1))

def difference : Nat → (Nat → Int) → Int
  | 0,f => f 0
  | k+1,f => difference k f-difference k (fun i => f (i+1))

theorem product_append (a : Int) (k : Nat) :
    intervalProduct a (k+1)=intervalProduct a k*(a+2*((↑k : Int)+1)) := by
  induction k generalizing a with
  | zero => simp [intervalProduct]
  | succ k ih =>
    change a*intervalProduct (a+2) (k+1)=a*intervalProduct (a+2) k*(a+2*((↑(k+1 : Nat) : Int)+1))
    rw [ih (a+2)]
    have e : a+2+2*((↑k : Int)+1)=a+2*((↑(k+1 : Nat) : Int)+1) := by omega
    rw [e,Int.mul_assoc]

theorem product_pos {a : Int} (h : 0<a) (k : Nat) : 0<intervalProduct a k := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih => exact Int.mul_pos h (ih (by omega))

theorem scaled_factorial_pos (k : Nat) : 0<scaledFactorial k := by
  induction k with
  | zero => decide
  | succ k ih => exact Int.mul_pos ih (by omega)

/-- If f(i) is an exact integer value of L/(a+2i), the alternating
finite difference has value L*2^k*k! divided by the interval product.
The proof is cross-multiplied, so no rational type is needed. -/
theorem difference_identity (k : Nat) (a L : Int) (f : Nat → Int)
    (h : ∀ i,i≤k → (a+2*(↑i : Int))*f i=L) :
    intervalProduct a k*difference k f=L*scaledFactorial k := by
  induction k generalizing a f with
  | zero => simpa [intervalProduct,difference,scaledFactorial] using h 0 (by decide)
  | succ k ih =>
    have lo := ih a f (fun i hi => h i (by omega))
    have ht : ∀ i,i≤k → (a+2+2*(↑i : Int))*f (i+1)=L := by
      intro i hi
      have e : a+2+2*(↑i : Int)=a+2*(↑(i+1 : Nat) : Int) := by omega
      rw [e]
      exact h (i+1) (by omega)
    have hi := ih (a+2) (fun i => f (i+1)) ht
    rw [difference,Int.mul_sub]
    have l : intervalProduct a (k+1)*difference k f=
        (a+2*((↑k : Int)+1))*(L*scaledFactorial k) := by
      rw [product_append]
      calc
        _=(a+2*((↑k : Int)+1))*(intervalProduct a k*difference k f) := by ac_rfl
        _=_ := by rw [lo]
    have r : intervalProduct a (k+1)*difference k (fun i => f (i+1))=
        a*(L*scaledFactorial k) := by
      rw [intervalProduct,Int.mul_assoc,hi]
    rw [l,r,←Int.sub_mul]
    have e : a+2*((↑k : Int)+1)-a=2*((↑k : Int)+1) := by omega
    rw [e,scaledFactorial]
    ac_rfl

theorem product_large (k : Nat) {a : Int} (ha : 1<a) (hk : 2*(↑k : Int)<a) :
    (2:Int)^k*scaledFactorial k<intervalProduct a k := by
  induction k with
  | zero => simpa [scaledFactorial,intervalProduct] using ha
  | succ k ih =>
    have prev := ih (by omega)
    have b : 0<(4:Int)*((↑k : Int)+1) := by omega
    have le : 4*((↑k : Int)+1)≤a+2*((↑k : Int)+1) := by omega
    rw [product_append,scaledFactorial,Int.pow_succ]
    calc
      _=((2:Int)^k*scaledFactorial k)*(4*((↑k : Int)+1)) := by
        rw [show (4:Int)=2*2 from rfl]
        ac_rfl
      _<intervalProduct a k*(4*((↑k : Int)+1)) := Int.mul_lt_mul_of_pos_right prev b
      _≤intervalProduct a k*(a+2*((↑k : Int)+1)) :=
        Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt (product_pos (by omega) k))

/-- Every positive common multiple of the equally spaced integers
a,a+2,...,a+2k exceeds 2^k when a>1 and a>2k. -/
theorem common_multiple_large (k : Nat) {a L : Int}
    (ha : 1<a) (hk : 2*(↑k : Int)<a) (hp : 0<L)
    (h : ∀ i,i≤k → a+2*(↑i : Int) ∣ L) : (2:Int)^k<L := by
  let f := fun i : Nat => L/(a+2*(↑i : Int))
  have e : intervalProduct a k*difference k f=L*scaledFactorial k :=
    difference_identity k a L f (fun i hi => Int.mul_ediv_cancel_of_dvd (h i hi))
  have pp := product_pos (by omega : 0<a) k
  have fp := scaled_factorial_pos k
  have rp : 0<L*scaledFactorial k := Int.mul_pos hp fp
  have dp : 0<difference k f := by
    apply Classical.byContradiction
    intro no
    have dn : difference k f≤0 := by omega
    have bad := Int.mul_le_mul_of_nonneg_left dn (Int.le_of_lt pp)
    rw [Int.mul_zero,e] at bad
    omega
  have bound : intervalProduct a k≤L*scaledFactorial k := by
    rw [←e]
    have one : 1≤difference k f := by omega
    simpa using Int.mul_le_mul_of_nonneg_left one (Int.le_of_lt pp)
  exact Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le (product_large k ha hk) bound)
    (Int.le_of_lt fp)

end PvsNP.CNF.BooleanPolynomial.ModulusCover
