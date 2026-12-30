import PvsNP.BooleanCNF

/-! The unique Boolean quotient polynomial extends to arbitrary
integer points by multilinear interpolation. It is not evaluated
by ordinary arithmetic multiplication before reduction. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def monomialAt : Bits → List Int → Int
  | [],[] => 1
  | b::bs,x::xs => (if b then x else 1)*monomialAt bs xs
  | _,_ => 0

def evalAt (xs : List Int) : Poly → Int
  | [] => 0
  | t::ts => t.2*monomialAt t.1 xs+evalAt xs ts

def interpolate : List Int → (Bits → Int) → Int
  | [],f => f []
  | x::xs,f => (1-x)*interpolate xs (fun w => f (false::w))+
      x*interpolate xs (fun w => f (true::w))

theorem interpolate_add (xs : List Int) (f g : Bits → Int) :
    interpolate xs (fun w => f w+g w)=interpolate xs f+interpolate xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [interpolate,ih,Int.mul_add]
    omega

theorem interpolate_mul (xs : List Int) (k : Int) (f : Bits → Int) :
    interpolate xs (fun w => k*f w)=k*interpolate xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [interpolate,ih,Int.mul_add]
    ac_rfl

theorem interpolate_congr (xs : List Int) {f g : Bits → Int}
    (h : ∀ w,w.length=xs.length → f w=g w) :
    interpolate xs f=interpolate xs g := by
  induction xs generalizing f g with
  | nil => exact h [] rfl
  | cons x xs ih =>
    simp only [interpolate]
    rw [ih (fun w l => h (false::w) (by simp [l])),
      ih (fun w l => h (true::w) (by simp [l]))]

theorem interpolate_zero (xs : List Int) : interpolate xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [interpolate,ih]

theorem monomial_interpolate {s : Bits} {xs : List Int} (h : s.length=xs.length) :
    monomialAt s xs=interpolate xs (fun w => indicator (contained s w)) := by
  induction xs generalizing s with
  | nil => cases s <;> simp_all [monomialAt,interpolate,contained,indicator]
  | cons x xs ih =>
    cases s with
    | nil => simp at h
    | cons b bs =>
      have tail := ih (by simpa using h : bs.length=xs.length)
      cases b
      · simp only [monomialAt,Bool.false_eq_true,ite_false,Int.one_mul,interpolate,contained,
          Bool.not_false,Bool.true_or,Bool.true_and]
        rw [←tail]
        rw [Int.sub_mul,Int.one_mul]
        omega
      · simp only [monomialAt,ite_true,interpolate,contained,Bool.not_true,Bool.false_or,
          Bool.false_and,Bool.true_and]
        change x*monomialAt bs xs=(1-x)*interpolate xs (fun _ => indicator false)+
          x*interpolate xs (fun w => indicator (contained bs w))
        rw [←tail]
        simp [indicator,interpolate_zero]

theorem extension_exact {xs : List Int} {p : Poly} (h : Fits xs.length p) :
    evalAt xs p=interpolate xs (fun w => eval w p) := by
  induction p with
  | nil => exact (interpolate_zero xs).symm
  | cons t ts ih =>
    have tail := ih (fun u hu => h u (by simp [hu]))
    simp only [evalAt,eval,interpolate_add,interpolate_mul]
    rw [monomial_interpolate (h t (by simp)),tail]

theorem extension_normalize {xs : List Int} {p : Poly} (h : Fits xs.length p) :
    evalAt xs (normalize p)=evalAt xs p := by
  rw [extension_exact (fits_normalize h),extension_exact h]
  exact interpolate_congr xs (fun w _ => eval_normalize w p)

theorem cnf_extension (xs : List Int) (f : Formula) (h : Bounded xs.length f) :
    evalAt xs (cnfPoly xs.length f)=interpolate xs (fun w => indicator (formulaSat w f)) := by
  rw [extension_exact (fits_cnf xs.length f)]
  apply interpolate_congr
  intro w l
  rw [←l,eval_cnf w f (l.symm ▸ h)]

/-- The Boolean quotient has zero product x(1-x). An ordinary
integer evaluation at x=2 multiplies the two factors to -2. -/
theorem quotient_product_not_ordinary :
    evalAt [2] (mul (varPoly 1 0) (sub (constant 1 1) (varPoly 1 0)))=0 ∧
    evalAt [2] (varPoly 1 0)*evalAt [2] (sub (constant 1 1) (varPoly 1 0))=(-2:Int) := by
  decide

theorem zero_extension_iff {n : Nat} {p : Poly} (h : Fits n p) :
    normalize p=[] ↔ ∀ xs : List Int,xs.length=n → evalAt xs p=0 := by
  constructor
  · intro z xs l
    have hn : Fits xs.length p := l.symm ▸ h
    rw [←extension_normalize hn,z]
    rfl
  · intro z
    apply (normal_zero_iff h).mpr
    intro a l
    have point : (a.map indicator).length=n := by simp [l]
    have e := z (a.map indicator) point
    have at_bool (w : Bits) (f : Bits → Int) :
        interpolate (w.map indicator) f=f w := by
      induction w generalizing f with
      | nil => rfl
      | cons b bs ih => cases b <;> simp [interpolate,indicator,ih]
    rw [extension_exact (point.symm ▸ h),at_bool] at e
    exact e

end PvsNP.CNF.BooleanPolynomial
