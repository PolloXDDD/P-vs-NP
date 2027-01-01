import PvsNP.BooleanClosureEdgeMasks

/-! Top coefficients of binary-clause falsity polynomials and their
single-literal products. Four (respectively eight) terms are enough
to inspect every sign pattern. Lower terms cannot contribute to the
degree-two (respectively degree-three) signature. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open DecisionDiagram.Branching.CoverTable (union)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def mono (n : Nat) (is : List Nat) : Poly := [(indexMask n is,1)]

def factor (n : Nat) (l : Literal) : Poly :=
  mono n [l.index] ++ if l.positive then mono n [] else []

def edgePoly (n : Nat) (a b : Literal) : Poly := mul (factor n a) (factor n b)

def triplePoly (n : Nat) (a b l : Literal) : Poly := mul (edgePoly n a b) (factor n l)

theorem fits_mono (n : Nat) (is : List Nat) : Fits n (mono n is) := by
  simp [Fits,mono,index_mask_length]

theorem fits_factor (n : Nat) (l : Literal) : Fits n (factor n l) := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact fits_mono _ _ t h
  · split at h
    · exact fits_mono _ _ t h
    · contradiction

theorem eval_factor_equiv (n : Nat) (l : Literal) (hl : l.index<n) :
    Equivalent n (factor n l) (literalFalse n l) := by
  intro a al
  subst n
  unfold factor literalFalse
  have ev := eval_variable a l.index hl
  have zero := eval_constant a 1
  have mono1 : mono a.length [l.index]=varPoly a.length l.index := by simp [mono,varPoly,singleton_mask]
  have mono0 : mono a.length []=constant a.length 1 := by simp [mono,constant,empty_mask]
  rw [mono1,mono0]
  cases sign : l.positive
  · simp
  · simp only [ite_true,eval_append,eval_sub,ev,zero]
    cases a[l.index] <;> rfl

theorem edge_equiv {n : Nat} {a b : Literal} (ha : a.index<n) (hb : b.index<n) :
    Equivalent n (edgePoly n a b) (clauseFalse n [a,b]) := by
  intro w wl
  subst n
  unfold edgePoly
  rw [eval_mul (fits_factor _ _) (fits_factor _ _),odd_mul,
    eval_factor_equiv _ _ ha w rfl,eval_factor_equiv _ _ hb w rfl]
  have fit₁ := fits_literal w.length a
  have fit₂ := fits_literal w.length b
  simp only [clauseFalse,eval_normalize]
  rw [eval_mul fit₁ (fits_normalize (fits_mul fit₂ (fits_constant _ _))),eval_normalize,
    eval_mul fit₂ (fits_constant _ _),eval_constant,Int.mul_one,odd_mul]

theorem triple_equiv {n : Nat} {a b l : Literal} (ha : a.index<n) (hb : b.index<n) (hl : l.index<n) :
    Equivalent n (triplePoly n a b l) (mul (clauseFalse n [a,b]) (literalFalse n l)) := by
  intro w wl
  subst n
  unfold triplePoly edgePoly
  rw [eval_mul (fits_mul (fits_factor _ _) (fits_factor _ _)) (fits_factor _ _),
    eval_mul (fits_clause_false _ _) (fits_literal _ _),odd_mul,odd_mul,
    show odd (eval w (mul (factor w.length a) (factor w.length b)))=odd (eval w (clauseFalse w.length [a,b])) from edge_equiv ha hb w rfl,eval_factor_equiv _ _ hl w rfl]

theorem short_mask_ne {n : Nat} {s : Bits} (is : List Nat)
    (h : is.length<weight s) : indexMask n is≠s := by
  intro e
  have w := index_mask_weight_le n is
  rw [e] at w
  omega

theorem edge_top {n : Nat} {a b : Literal} {s : Bits} (w : weight s=2) :
    odd (coefficient s (edgePoly n a b))=(indexMask n [a.index,b.index]==s) := by
  have e0 := short_mask_ne (n := n) (s := s) [] (by simp [w])
  have ea := short_mask_ne (n := n) (s := s) [a.index] (by simp [w])
  have eb := short_mask_ne (n := n) (s := s) [b.index] (by simp [w])
  cases sa : a.positive <;> cases sb : b.positive <;>
    simp [edgePoly,factor,sa,sb,mono,mul,mulTerm,index_union,coefficient,e0,ea,eb]
  all_goals split <;> simp_all [odd_one,odd_zero]

theorem triple_top {n : Nat} {a b l : Literal} {s : Bits} (w : weight s=3) :
    odd (coefficient s (triplePoly n a b l))=(indexMask n [a.index,b.index,l.index]==s) := by
  have e0 := short_mask_ne (n := n) (s := s) [] (by simp [w])
  have ea := short_mask_ne (n := n) (s := s) [a.index] (by simp [w])
  have eb := short_mask_ne (n := n) (s := s) [b.index] (by simp [w])
  have el := short_mask_ne (n := n) (s := s) [l.index] (by simp [w])
  have eab := short_mask_ne (n := n) (s := s) [a.index,b.index] (by simp [w])
  have eal := short_mask_ne (n := n) (s := s) [a.index,l.index] (by simp [w])
  have ebl := short_mask_ne (n := n) (s := s) [b.index,l.index] (by simp [w])
  cases sa : a.positive <;> cases sb : b.positive <;> cases sl : l.positive <;>
    simp [triplePoly,edgePoly,factor,sa,sb,sl,mono,mul,mulTerm,index_union,coefficient,e0,ea,eb,el,eab,eal,ebl]
  all_goals split <;> simp_all [odd_one,odd_zero]

theorem clause_top {n : Nat} {a b : Literal} {s : Bits} (ha : a.index<n) (hb : b.index<n)
    (len : s.length=n) (w : weight s=2) :
    odd (coefficient s (reduce (clauseFalse n [a,b])))=(indexMask n [a.index,b.index]==s) := by
  rw [equivalent_coeff (fits_reduce (fits_clause_false _ _))
    (fits_mul (fits_factor _ _) (fits_factor _ _))
    (fun x xl => (odd_reduce x _).trans ((edge_equiv ha hb x xl).symm)) s len]
  exact edge_top w

theorem clause_product_top {n : Nat} {a b l : Literal} {s : Bits}
    (ha : a.index<n) (hb : b.index<n) (hl : l.index<n)
    (len : s.length=n) (w : weight s=3) :
    odd (coefficient s (mul (reduce (clauseFalse n [a,b])) (literalFalse n l)))=
      (indexMask n [a.index,b.index,l.index]==s) := by
  have eq := product_equiv (l := l) (fits_reduce (fits_clause_false n [a,b]))
    (fits_clause_false n [a,b]) (reduce_equiv n _)
  rw [equivalent_coeff (fits_mul (fits_reduce (fits_clause_false _ _)) (fits_literal _ _))
    (fits_mul (fits_mul (fits_factor _ _) (fits_factor _ _)) (fits_factor _ _))
    (fun x xl => (eq x xl).trans ((triple_equiv ha hb hl x xl).symm)) s len]
  exact triple_top w

/-- Multiplication at one of the clause's two variable positions
is either the same clause falsity polynomial or zero in F2. -/
theorem incident_product {n : Nat} {a b l : Literal}
    (ha : a.index<n) (hb : b.index<n) (hl : l.index<n)
    (inc : a.index=l.index ∨ b.index=l.index) :
    Equivalent n (product n (reduce (clauseFalse n [a,b])) l)
      (if (a.index=l.index ∧ a.positive=l.positive) ∨
          (b.index=l.index ∧ b.positive=l.positive) then reduce (clauseFalse n [a,b]) else []) := by
  intro w wl
  subst n
  have bnd : ∀ x∈[a,b],x.index<w.length := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> assumption
  unfold product
  rw [odd_reduce,eval_mul (fits_reduce (fits_clause_false _ _)) (fits_literal _ _),
    odd_mul,odd_reduce,eval_clause_false w [a,b] bnd,eval_literal_false w l hl]
  have clauseEq : odd (eval w (reduce (clauseFalse w.length [a,b]))) =
      odd (indicator (!(clauseSat w [a,b]))) := by rw [odd_reduce,eval_clause_false w _ bnd]
  by_cases same : (a.index=l.index ∧ a.positive=l.positive) ∨
          (b.index=l.index ∧ b.positive=l.positive)
  · simp only [same,ite_true,clauseEq]
    have trueEq : litSat w a=litSat w l ∨ litSat w b=litSat w l := by
      rcases same with ⟨e,s⟩|⟨e,s⟩
      · exact Or.inl (by simp [litSat,e,s])
      · exact Or.inr (by simp [litSat,e,s])
    rcases trueEq with e|e
    · simp only [clauseSat,List.any_cons,List.any_nil,Bool.or_false,e]
      cases litSat w l <;> cases litSat w b <;> rfl
    · simp only [clauseSat,List.any_cons,List.any_nil,Bool.or_false,e]
      cases litSat w l <;> cases litSat w a <;> rfl
  · simp only [same,ite_false]
    have trueEq : litSat w a= !(litSat w l) ∨ litSat w b= !(litSat w l) := by
      rcases inc with e|e
      · have ne : a.positive≠l.positive := fun s => same (Or.inl ⟨e,s⟩)
        apply Or.inl
        unfold litSat
        rw [e]
        cases sa : a.positive <;> cases sl : l.positive <;>
          cases v : w[l.index]?.getD false <;> simp_all
      · have ne : b.positive≠l.positive := fun s => same (Or.inr ⟨e,s⟩)
        apply Or.inr
        unfold litSat
        rw [e]
        cases sb : b.positive <;> cases sl : l.positive <;>
          cases v : w[l.index]?.getD false <;> simp_all
    rcases trueEq with e|e
    · simp only [clauseSat,List.any_cons,List.any_nil,Bool.or_false,e]
      cases litSat w l <;> cases litSat w b <;> rfl
    · simp only [clauseSat,List.any_cons,List.any_nil,Bool.or_false,e]
      cases litSat w l <;> cases litSat w a <;> rfl

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
