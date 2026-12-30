import PvsNP.BooleanNormal

/-! Arithmetization of arbitrary CNFs in the Boolean quotient.
The normalized polynomial is empty exactly for UNSAT. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)

def litSat (a : Bits) (l : Literal) : Bool := a[l.index]?.getD false==l.positive
def clauseSat (a : Bits) (c : Clause) : Bool := c.any (litSat a)
def formulaSat (a : Bits) (f : Formula) : Bool := f.all (clauseSat a)

def Bounded (n : Nat) (f : Formula) : Prop := ∀ c∈f,∀ l∈c,l.index<n

def literalFalse (n : Nat) (l : Literal) : Poly :=
  if l.positive then sub (constant n 1) (varPoly n l.index) else varPoly n l.index

def clauseFalse (n : Nat) : Clause → Poly
  | [] => constant n 1
  | l::ls => normalize (mul (literalFalse n l) (clauseFalse n ls))

def clausePoly (n : Nat) (c : Clause) : Poly :=
  normalize (sub (constant n 1) (clauseFalse n c))

def cnfPoly (n : Nat) : Formula → Poly
  | [] => constant n 1
  | c::cs => normalize (mul (clausePoly n c) (cnfPoly n cs))

theorem indicator_not (b : Bool) : indicator (!b)=1-indicator b := by cases b <;> decide

theorem fits_literal (n : Nat) (l : Literal) : Fits n (literalFalse n l) := by
  unfold literalFalse
  split
  · exact fits_sub (fits_constant n 1) (fits_variable n l.index)
  · exact fits_variable n l.index

theorem fits_clause_false (n : Nat) (c : Clause) : Fits n (clauseFalse n c) := by
  induction c with
  | nil => exact fits_constant n 1
  | cons l ls ih => exact fits_normalize (fits_mul (fits_literal n l) ih)

theorem fits_clause (n : Nat) (c : Clause) : Fits n (clausePoly n c) :=
  fits_normalize (fits_sub (fits_constant n 1) (fits_clause_false n c))

theorem fits_cnf (n : Nat) (f : Formula) : Fits n (cnfPoly n f) := by
  induction f with
  | nil => exact fits_constant n 1
  | cons c cs ih => exact fits_normalize (fits_mul (fits_clause n c) ih)

theorem eval_literal_false (a : Bits) (l : Literal) (h : l.index<a.length) :
    eval a (literalFalse a.length l)=indicator (!(litSat a l)) := by
  unfold literalFalse litSat
  rw [List.getElem?_eq_getElem h]
  obtain ⟨i,b⟩ := l
  cases b
  · simp only [Bool.false_eq_true,ite_false,eval_variable a i h,Option.getD_some]
    cases e : a[i] <;> simp [indicator]
  · simp only [ite_true,eval_sub,eval_constant,eval_variable a i h,Option.getD_some]
    cases e : a[i] <;> simp [indicator]

theorem eval_clause_false (a : Bits) (c : Clause) (h : ∀ l∈c,l.index<a.length) :
    eval a (clauseFalse a.length c)=indicator (!(clauseSat a c)) := by
  induction c with
  | nil => rw [clauseFalse,eval_constant]; rfl
  | cons l ls ih =>
    rw [clauseFalse,eval_normalize,eval_mul (fits_literal a.length l) (fits_clause_false a.length ls),
      eval_literal_false a l (h l (by simp)),ih (fun x hx => h x (by simp [hx])),
      ←indicator_and]
    change indicator (!litSat a l && !clauseSat a ls)=indicator (!(litSat a l || clauseSat a ls))
    cases litSat a l <;> cases clauseSat a ls <;> rfl

theorem eval_clause (a : Bits) (c : Clause) (h : ∀ l∈c,l.index<a.length) :
    eval a (clausePoly a.length c)=indicator (clauseSat a c) := by
  rw [clausePoly,eval_normalize,eval_sub,eval_constant,eval_clause_false a c h,indicator_not]
  omega

theorem eval_cnf (a : Bits) (f : Formula) (h : Bounded a.length f) :
    eval a (cnfPoly a.length f)=indicator (formulaSat a f) := by
  induction f with
  | nil => rw [cnfPoly,eval_constant]; rfl
  | cons c cs ih =>
    rw [cnfPoly,eval_normalize,eval_mul (fits_clause a.length c) (fits_cnf a.length cs),
      eval_clause a c (h c (by simp)),ih (fun d hd => h d (by simp [hd])),
      ←indicator_and]
    rfl

theorem formulaSat_check {a : Bits} {f : Formula} (h : Bounded a.length f) :
    formulaSat a f=check a f := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    apply List.all_eq_true.mpr
    intro c hc
    have e := List.all_eq_true.mp yes c hc
    obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp e
    apply (clauseOK_spec a false c).mpr
    refine ⟨h c hc,Or.inr ⟨l,hl,?_⟩⟩
    unfold litSat at eq
    rw [List.getElem?_eq_getElem (h c hc l hl)] at eq ⊢
    simpa using eq
  · intro yes
    apply List.all_eq_true.mpr
    intro c hc
    have e := List.all_eq_true.mp yes c hc
    obtain ⟨l,hl,eq⟩ := ((clauseOK_spec a false c).mp e).2.resolve_left (by decide)
    exact List.any_eq_true.mpr ⟨l,hl,by simp [litSat,eq]⟩

theorem bounded_sat {n : Nat} {f : Formula} (h : Bounded n f) :
    Satisfiable f ↔ ∃ a : Bits,a.length=n ∧ formulaSat a f=true := by
  constructor
  · rintro ⟨a,ha⟩
    let w : Bits := List.ofFn fun i : Fin n => a i.val
    have len : w.length=n := by simp [w]
    refine ⟨w,len,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨l,hl,e⟩ := ha c hc
    have lt : l.index<w.length := by rw [len]; exact h c hc l hl
    apply List.any_eq_true.mpr
    refine ⟨l,hl,?_⟩
    unfold litSat
    rw [List.getElem?_eq_getElem lt]
    simp [w,e]
  · rintro ⟨a,len,ok⟩
    apply check_sound (w := a)
    rw [←formulaSat_check (len.symm ▸ h)]
    exact ok

theorem polynomial_sat {n : Nat} {f : Formula} (h : Bounded n f) :
    normalize (cnfPoly n f)≠[] ↔ Satisfiable f := by
  rw [bounded_sat h]
  constructor
  · intro nonzero
    apply Classical.byContradiction
    intro no
    apply nonzero
    apply (normal_zero_iff (fits_cnf n f)).mpr
    intro a len
    have bad : formulaSat a f=false := by
      cases e : formulaSat a f
      · rfl
      · exact False.elim (no ⟨a,len,e⟩)
    rw [←len,eval_cnf a f (len.symm ▸ h)]
    simp [indicator,bad]
  · rintro ⟨a,len,ok⟩ e
    have z := (normal_zero_iff (fits_cnf n f)).mp e a len
    rw [←len,eval_cnf a f (len.symm ▸ h),ok] at z
    contradiction

def algebraicSAT (f : Formula) : Bool :=
  !(normalize (cnfPoly (formulaCode f).length f)).isEmpty

theorem algebraicSAT_correct (f : Formula) : algebraicSAT f=true ↔ Satisfiable f := by
  have h : Bounded (formulaCode f).length f := fun _ hc _ hl => lit_lt_formula hc hl
  simpa [algebraicSAT] using polynomial_sat h

end PvsNP.CNF.BooleanPolynomial
