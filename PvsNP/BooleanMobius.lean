import PvsNP.BooleanWeighted

/-! Explicit Boolean-lattice Möbius inversion. Each coefficient is a
signed sum of evaluations on its support subcube, so a 0/1-valued
function has coefficient magnitude at most 2^|support|. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def mobius : Bits → (Bits → Int) → Int
  | [],f => f []
  | false::s,f => mobius s (fun w => f (false::w))
  | true::s,f => mobius s (fun w => f (true::w))-mobius s (fun w => f (false::w))

theorem mobius_sub (s : Bits) (f g : Bits → Int) :
    mobius s (fun w => f w-g w)=mobius s f-mobius s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [mobius,ih] <;> omega

theorem mobius_congr (s : Bits) {f g : Bits → Int}
    (h : ∀ w,w.length=s.length → f w=g w) : mobius s f=mobius s g := by
  induction s generalizing f g with
  | nil => exact h [] rfl
  | cons b bs ih =>
    cases b
    · exact ih (fun w l => h (false::w) (by simp [l]))
    · simp only [mobius]
      rw [ih (fun w l => h (true::w) (by simp [l])),
        ih (fun w l => h (false::w) (by simp [l]))]

theorem coefficient_mobius {s : Bits} {p : Poly} (h : Fits s.length p) :
    coefficient s p=mobius s (fun w => eval w p) := by
  induction s generalizing p with
  | nil => exact zero_base_coeff h
  | cons b bs ih =>
    rw [coefficient_slice h]
    cases b
    · change coefficient bs (slice false p)=mobius bs (fun w => eval (false::w) p)
      rw [ih (slice_fits h false)]
      exact mobius_congr bs (fun w _ => (eval_slice_false h w).symm)
    · change coefficient bs (slice true p)=mobius bs (fun w => eval (true::w) p)-
        mobius bs (fun w => eval (false::w) p)
      rw [←mobius_sub,ih (slice_fits h true)]
      apply mobius_congr
      intro w _
      rw [eval_slice_true h,eval_slice_false h]
      omega

theorem mobius_abs_bound (s : Bits) (f : Bits → Int) (k : Nat)
    (h : ∀ w,w.length=s.length → (f w).natAbs≤k) :
    (mobius s f).natAbs≤2^(s.count true)*k := by
  induction s generalizing f with
  | nil => simpa [mobius] using h [] rfl
  | cons b bs ih =>
    have lo := ih (fun w => f (false::w)) (fun w l => h (false::w) (by simp [l]))
    have hi := ih (fun w => f (true::w)) (fun w l => h (true::w) (by simp [l]))
    cases b
    · simpa [mobius] using lo
    · have t := Int.natAbs_add_le (mobius bs (fun w => f (true::w)))
          (-(mobius bs (fun w => f (false::w))))
      rw [Int.natAbs_neg] at t
      change (mobius bs (fun w => f (true::w))-mobius bs (fun w => f (false::w))).natAbs≤_
      change (mobius bs (fun w => f (true::w))-mobius bs (fun w => f (false::w))).natAbs≤_ at t
      simp only [List.count_cons_self,Nat.pow_succ]
      rw [Nat.mul_comm (2^(bs.count true)) 2,Nat.mul_assoc]
      omega

theorem cnf_coefficient_bound {n : Nat} {f : Formula} (h : Bounded n f)
    {s : Bits} (len : s.length=n) :
    (coefficient s (cnfPoly n f)).natAbs≤2^(s.count true) := by
  have fits : Fits s.length (cnfPoly n f) := len.symm ▸ fits_cnf n f
  rw [coefficient_mobius fits]
  have b := mobius_abs_bound s (fun w => eval w (cnfPoly n f)) 1 (by
    intro w l
    have e : w.length=n := l.trans len
    rw [←e,eval_cnf w f (e.symm ▸ h)]
    cases formulaSat w f <;> decide)
  simpa using b

theorem normal_coefficient_bound {n : Nat} {f : Formula} (h : Bounded n f)
    {t : Term} (ht : t∈normalize (cnfPoly n f)) :
    t.2.natAbs≤2^(t.1.count true) := by
  have fit := fits_normalize (fits_cnf n f)
  have len := fit t ht
  have eq := coefficient_unique (normalize_unique _) ht
  rw [←eq,coefficient_mobius (len.symm ▸ fit)]
  have b := mobius_abs_bound t.1 (fun w => eval w (normalize (cnfPoly n f))) 1 (by
    intro w l
    rw [eval_normalize w]
    have e : w.length=n := l.trans len
    rw [←e,eval_cnf w f (e.symm ▸ h)]
    cases formulaSat w f <;> decide)
  simpa using b

theorem one_point_not_enough :
    Satisfiable [[⟨0,true⟩,⟨1,true⟩]] ∧
      evalAt [2,2] (cnfPoly 2 [[⟨0,true⟩,⟨1,true⟩]])=0 := by
  constructor
  · exact ⟨fun _ => true,by simp⟩
  · decide

end PvsNP.CNF.BooleanPolynomial
