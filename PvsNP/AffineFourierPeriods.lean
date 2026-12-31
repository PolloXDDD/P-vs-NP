import PvsNP.AffineFourierQuotientCount
import PvsNP.AffineFourierRankIdentity

/-! Semantic periods are exactly the annihilator of the nonzero
Walsh spectrum, not necessarily of the literal masks. This theorem
does not assume an efficient way to compute that spectrum. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Term Poly normalize coefficient)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def SemanticPeriod (n : Nat) (f : FormCNF) (k : Bits) : Prop :=
  k.length=n ∧ ∀ a : Bits, a.length=n → testForms f (addBits a k)=testForms f a

def phaseShift (k : Bits) (p : Poly) : Poly :=
  p.map fun t => (t.1,t.2*chi t.1 k)

theorem chi_shift (s a k : Bits) : chi s (addBits a k)=chi s a*chi s k := by
  rw [chi_symm s (addBits a k),chi_add,chi_symm a s,chi_symm k s]

theorem eval_shift (k a : Bits) (p : Poly) :
    eval a (phaseShift k p)=eval (addBits a k) p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [phaseShift,List.map_cons,eval,chi_shift]
    change t.2*chi t.1 k*chi t.1 a+eval a (phaseShift k ts)=_
    rw [ih]
    congr 1
    ac_rfl

theorem coefficient_shift (s k : Bits) (p : Poly) :
    coefficient s (phaseShift k p)=coefficient s p*chi s k := by
  induction p with
  | nil => simp [phaseShift,coefficient]
  | cons t ts ih =>
    change (if t.1=s then t.2*chi t.1 k else 0)+coefficient s (phaseShift k ts)=
      ((if t.1=s then t.2 else 0)+coefficient s ts)*chi s k
    rw [ih,Int.add_mul]
    by_cases e : t.1=s <;> simp [e]

theorem shift_fits {n : Nat} {p : Poly} (hp : BooleanPolynomial.Fits n p) (k : Bits) :
    BooleanPolynomial.Fits n (phaseShift k p) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact hp u hu

def spectralRows (p : Poly) : System := p.map fun t => (t.1,false)

theorem spectral_rows_bounded {n : Nat} {p : Poly} (hp : BooleanPolynomial.Fits n p) :
    Bounded n (spectralRows p) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact Nat.le_of_eq (hp t ht)

theorem spectral_zero (n : Nat) (p : Poly) :
    Model (spectralRows p) (List.replicate n false) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact dot_right_zero _ _

theorem eval_period_of_rows {p : Poly} {k : Bits}
    (h : Model (spectralRows p) k) (a : Bits) :
    eval (addBits a k) p=eval a p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have ht : dot t.1 k=false := h (t.1,false) (by simp [spectralRows])
    have tail : Model (spectralRows ts) k := fun r hr => h r (by simp [spectralRows] at hr ⊢; exact Or.inr hr)
    rw [eval,eval,chi_shift,ih tail]
    simp [chi,ht,phase]

theorem rows_of_eval_period {n : Nat} {p : Poly} {k : Bits}
    (hp : BooleanPolynomial.Fits n p) (u : BooleanPolynomial.Unique p)
    (nz : ∀ t∈p,t.2≠0)
    (h : ∀ a : Bits,a.length=n → eval (addBits a k) p=eval a p) :
    Model (spectralRows p) k := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have e := coefficient_ext (hp t ht) (shift_fits hp k) hp (fun a ha => by rw [eval_shift,h a ha])
  rw [coefficient_shift,BooleanPolynomial.coefficient_unique u ht] at e
  change dot t.1 k=false
  cases d : dot t.1 k with
  | false => rfl
  | true =>
    simp [chi,d,phase] at e
    exact False.elim (nz t ht (by omega))

def semanticPoly (n : Nat) (f : FormCNF) : Poly := normalize (formulaProduct n f)
def semanticRows (n : Nat) (f : FormCNF) : System := spectralRows (semanticPoly n f)

theorem semantic_poly_eval (n : Nat) (f : FormCNF) (a : Bits) :
    eval a (semanticPoly n f)=(2:Int)^degree f*indicator (testForms f a) := by
  rw [semanticPoly,eval_normalize,formula_product_eval]

theorem semantic_rows_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    Bounded n (semanticRows n f) :=
  spectral_rows_bounded (BooleanPolynomial.fits_normalize (formula_product_fits hf))

theorem semantic_period_iff {n : Nat} {f : FormCNF} {k : Bits}
    (hf : FormBounded n f) (hk : k.length=n) :
    SemanticPeriod n f k ↔ Model (semanticRows n f) k := by
  constructor
  · intro h
    apply rows_of_eval_period (BooleanPolynomial.fits_normalize (formula_product_fits hf))
      (BooleanPolynomial.normalize_unique _) (fun t ht => BooleanPolynomial.normalize_nonzero ht)
    intro a ha
    change eval (addBits a k) (semanticPoly n f)=eval a (semanticPoly n f)
    rw [semantic_poly_eval,semantic_poly_eval,h.2 a ha]
  · intro h
    refine ⟨hk,fun a ha => ?_⟩
    have e := eval_period_of_rows h a
    rw [semantic_poly_eval,semantic_poly_eval] at e
    have z : (2:Int)^degree f≠0 := Int.ne_of_gt (Int.pow_pos (by decide))
    have q := Int.eq_of_mul_eq_mul_left z e
    cases x : testForms f (addBits a k) <;> cases y : testForms f a <;> simp_all [indicator]

theorem literal_kernel_is_period {n : Nat} {f : FormCNF} {k : Bits}
    (hk : k.length=n) (h : Model (homogeneous f) k) : SemanticPeriod n f k :=
  ⟨hk,fun a _ => kernel_test_invariant h a⟩

theorem semantic_plan_exists {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    ∃ p,buildPlan n (semanticRows n f)=some p := by
  obtain ⟨p,w,e,_,_⟩ := plan_complete (semantic_rows_bounded hf) (by simp) (spectral_zero n (semanticPoly n f))
  exact ⟨p,e⟩

end PvsNP.CNF.Affine.Fourier
