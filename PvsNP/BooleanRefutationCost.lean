import PvsNP.BooleanRefutation

/-! Explicit sparse-term and coefficient-comparison charges for the
checker. These are operation counts on a list representation,
not unit-cost arithmetic on arbitrary integers. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Refutation

theorem add_term_length (t : Term) (p : Poly) : (addTerm t p).length≤p.length+1 := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    unfold addTerm
    split <;> simp <;> omega

theorem merge_length (p : Poly) : (merge p).length≤p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [merge,List.length_cons]
    exact Nat.le_trans (add_term_length t _) (by omega)

theorem normalize_length (p : Poly) : (normalize p).length≤p.length :=
  Nat.le_trans (List.length_filter_le _ _) (merge_length p)

theorem mul_length (p q : Poly) : (mul p q).length=p.length*q.length := by
  induction p with
  | nil => simp [mul]
  | cons t ts ih =>
    change (q.map (mulTerm t)++mul ts q).length=_
    simp [ih,Nat.add_mul,Nat.add_comm]

theorem literal_false_length (n : Nat) (l : Literal) : (literalFalse n l).length≤2 := by
  unfold literalFalse
  split <;> simp [sub,neg,constant,varPoly]

theorem clause_false_length (n : Nat) (c : Clause) : (clauseFalse n c).length≤2^c.length := by
  induction c with
  | nil => simp [clauseFalse,constant]
  | cons l ls ih =>
    rw [clauseFalse,List.length_cons,Nat.pow_succ]
    apply Nat.le_trans (normalize_length _)
    rw [mul_length]
    exact Nat.le_trans (Nat.mul_le_mul (literal_false_length n l) ih) (by rw [Nat.mul_comm]; exact Nat.le_refl _)

def terms : Certificate → Nat
  | [] => 0
  | h::hs => h.length+terms hs

def width : Formula → Nat
  | [] => 0
  | c::cs => max c.length (width cs)

theorem combine_length (n : Nat) (f : Formula) (hs : Certificate) :
    (combine n f hs).length≤2^width f*terms hs := by
  induction f generalizing hs with
  | nil => simp [combine]
  | cons c cs ih =>
    cases hs with
    | nil => simp [combine,terms]
    | cons p ps =>
      rw [combine,List.length_append,mul_length,terms,Nat.mul_add]
      apply Nat.add_le_add
      · rw [Nat.mul_comm p.length]
        apply Nat.mul_le_mul_right
        exact Nat.le_trans (clause_false_length n c)
          (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
      · exact Nat.le_trans (ih ps)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))

/-- The actual equality tests performed by one addTerm traversal. -/
def insertionTests (t : Term) : Poly → Nat
  | [] => 0
  | u::us => 1+if u.1=t.1 then 0 else insertionTests t us

theorem insertion_tests_le (t : Term) (p : Poly) : insertionTests t p≤p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    unfold insertionTests
    split <;> simp <;> omega

/-- Exact number of support-key equality tests in merge, with its
actual intermediate merged lists. -/
def mergeTests : Poly → Nat
  | [] => 0
  | t::ts => mergeTests ts+insertionTests t (merge ts)

theorem merge_tests_le (p : Poly) : mergeTests p≤p.length*p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have hi := Nat.le_trans (insertion_tests_le t (merge ts)) (merge_length ts)
    rw [mergeTests,List.length_cons,Nat.add_mul,Nat.mul_add]
    omega

/-- Normalize tests each merged coefficient once for zero. -/
def normalizationTests (p : Poly) : Nat := mergeTests p+(merge p).length

theorem normalization_tests_le (p : Poly) : normalizationTests p≤p.length*p.length+p.length :=
  Nat.add_le_add (merge_tests_le p) (merge_length p)

def rawResidual (n : Nat) (f : Formula) (hs : Certificate) : Poly :=
  sub (combine n f hs) (constant n 1)

theorem raw_residual_length (n : Nat) (f : Formula) (hs : Certificate) :
    (rawResidual n f hs).length≤2^width f*terms hs+1 := by
  unfold rawResidual sub neg
  simp only [List.length_append,List.length_map,constant,List.length_singleton]
  exact Nat.add_le_add_right (combine_length n f hs) 1

theorem residual_tests_bound (n : Nat) (f : Formula) (hs : Certificate) :
    normalizationTests (rawResidual n f hs)≤
      (2^width f*terms hs+1)^2+(2^width f*terms hs+1) := by
  have h := raw_residual_length n f hs
  exact Nat.le_trans (normalization_tests_le _) (by
    rw [Nat.pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul h h) h)

/-- Actual monomial-pair products in the expansion of a single
clause's falsity polynomial, including every intermediate product. -/
def clauseProducts (n : Nat) : Clause → Nat
  | [] => 0
  | l::ls => (literalFalse n l).length*(clauseFalse n ls).length+clauseProducts n ls

theorem clause_products_bound (n : Nat) (c : Clause) :
    clauseProducts n c≤c.length*2^c.length := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    have h := Nat.mul_le_mul (literal_false_length n l) (clause_false_length n ls)
    have pow : 2^ls.length≤2^(ls.length+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have tail := Nat.le_trans ih (Nat.mul_le_mul_left ls.length pow)
    rw [clauseProducts,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.pow_succ] at *
    omega


def clauseNormalizationTests (n : Nat) : Clause → Nat
  | [] => 0
  | l::ls => normalizationTests (mul (literalFalse n l) (clauseFalse n ls))+
      clauseNormalizationTests n ls

def testCap (w : Nat) : Nat := (2^w)*(2^w)+2^w

theorem test_cap_mono {a b : Nat} (h : a≤b) : testCap a≤testCap b := by
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) h
  exact Nat.add_le_add (Nat.mul_le_mul hpow hpow) hpow

theorem clause_tests_bound (n : Nat) (c : Clause) :
    clauseNormalizationTests n c≤c.length*testCap c.length := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    have pairs : (mul (literalFalse n l) (clauseFalse n ls)).length≤2^(ls.length+1) := by
      rw [mul_length,Nat.pow_succ,Nat.mul_comm _ 2]
      exact Nat.mul_le_mul (literal_false_length n l) (clause_false_length n ls)
    have head : normalizationTests (mul (literalFalse n l) (clauseFalse n ls))≤testCap (ls.length+1) :=
      Nat.le_trans (normalization_tests_le _) (Nat.add_le_add (Nat.mul_le_mul pairs pairs) pairs)
    have tail := Nat.le_trans ih (Nat.mul_le_mul_left ls.length (test_cap_mono (Nat.le_succ _)))
    rw [clauseNormalizationTests,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add tail head

def literals : Formula → Nat
  | [] => 0
  | c::cs => c.length+literals cs

def expansionProducts (n : Nat) (f : Formula) : Nat :=
  (f.map (clauseProducts n)).sum

def expansionTests (n : Nat) (f : Formula) : Nat :=
  (f.map (clauseNormalizationTests n)).sum

theorem expansion_products_bound (n : Nat) (f : Formula) :
    expansionProducts n f≤literals f*2^width f := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    change clauseProducts n c+expansionProducts n cs≤(c.length+literals cs)*2^max c.length (width cs)
    rw [Nat.add_mul]
    exact Nat.add_le_add
      (Nat.le_trans (clause_products_bound n c)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))))
      (Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))))

theorem expansion_tests_bound (n : Nat) (f : Formula) :
    expansionTests n f≤literals f*testCap (width f) := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    change clauseNormalizationTests n c+expansionTests n cs≤(c.length+literals cs)*testCap (max c.length (width cs))
    rw [Nat.add_mul]
    exact Nat.add_le_add
      (Nat.le_trans (clause_tests_bound n c) (Nat.mul_le_mul_left _ (test_cap_mono (Nat.le_max_left _ _))))
      (Nat.le_trans ih (Nat.mul_le_mul_left _ (test_cap_mono (Nat.le_max_right _ _))))

/-- Counts the monomial-pair products and normalization tests in
the aligned certificate checker, including all clause expansions.
Other list traversal and integer bit costs are not included. -/
def checkerCharge (n : Nat) (f : Formula) (hs : Certificate) : Nat :=
  expansionProducts n f+expansionTests n f+(combine n f hs).length+
    normalizationTests (rawResidual n f hs)

theorem checker_charge_bound (n : Nat) (f : Formula) (hs : Certificate) :
    checkerCharge n f hs≤literals f*(2^width f+testCap (width f))+
      2^width f*terms hs+(2^width f*terms hs+1)^2+(2^width f*terms hs+1) := by
  have a := expansion_products_bound n f
  have b := expansion_tests_bound n f
  have c := combine_length n f hs
  have d := residual_tests_bound n f hs
  unfold checkerCharge
  rw [Nat.mul_add]
  omega

end PvsNP.CNF.BooleanPolynomial.Refutation
