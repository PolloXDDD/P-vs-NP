import PvsNP.BooleanCalculusChains
import PvsNP.BooleanDegreeCost

/-! Reduction modulo two preserves all coefficients modulo two.
Boolean evaluations distinguish reduced F2 supports; this lets us
prove a derived row has small degree from a smaller equivalent
expression without assuming syntactic ordering of its monomials. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus
open Degree

theorem odd_zero_coefficients {n : Nat} {p : Poly} (h : Fits n p)
    (z : ∀ a : Bits,a.length=n → odd (eval a p)=false) :
    ∀ s : Bits,s.length=n → odd (coefficient s p)=false := by
  induction n generalizing p with
  | zero =>
    intro s hs
    have e : s=[] := List.length_eq_zero_iff.mp hs
    rw [e,zero_base_coeff h]
    exact z [] rfl
  | succ n ih =>
    have lo (a : Bits) (la : a.length=n) : odd (eval a (slice false p))=false := by
      rw [←eval_slice_false h]
      exact z (false::a) (by simp [la])
    have hi (a : Bits) (la : a.length=n) : odd (eval a (slice true p))=false := by
      have e := z (true::a) (by simp [la])
      rw [eval_slice_true h,odd_add,lo a la] at e
      simpa using e
    intro s hs
    cases s with
    | nil => simp at hs
    | cons b s =>
      have l : s.length=n := by simpa using hs
      rw [coefficient_slice h]
      cases b
      · exact ih (slice_fits h false) lo s l
      · exact ih (slice_fits h true) hi s l

theorem coefficient_append (s : Bits) (p q : Poly) :
    coefficient s (p++q)=coefficient s p+coefficient s q := by
  induction p with
  | nil => simp [coefficient]
  | cons t ts ih => simp only [List.cons_append,coefficient,ih]; omega

def Equivalent (n : Nat) (p q : Poly) : Prop :=
  ∀ a : Bits,a.length=n → odd (eval a p)=odd (eval a q)

theorem equivalent_coeff {n : Nat} {p q : Poly}
    (hp : Fits n p) (hq : Fits n q) (e : Equivalent n p q) :
    ∀ s : Bits,s.length=n → odd (coefficient s p)=odd (coefficient s q) := by
  intro s sl
  have fit : Fits n (p++q) := by
    intro t ht
    exact (List.mem_append.mp ht).elim (hp t) (hq t)
  have z : ∀ a : Bits,a.length=n → odd (eval a (p++q))=false := by
    intro a al
    rw [eval_append,odd_add,e a al]
    cases odd (eval a q) <;> rfl
  have c := odd_zero_coefficients fit z s sl
  rw [coefficient_append,odd_add] at c
  cases x : odd (coefficient s p) <;> cases y : odd (coefficient s q) <;> simp [x,y] at c ⊢

theorem reduce_unique (p : Poly) : Unique (reduce p) := by
  unfold reduce Unique
  rw [List.pairwise_map]
  exact (List.Pairwise.filter _ (merge_unique p))

theorem reduce_one {p : Poly} {t : Term} (h : t∈reduce p) : t.2=1 := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem reduce_equiv (n : Nat) (p : Poly) : Equivalent n (reduce p) p :=
  fun a _ => odd_reduce a p

theorem degree_of_equiv {n d : Nat} {p q : Poly}
    (hp : Fits n p) (hq : Fits n q) (e : Equivalent n p q)
    (h : degreeOK n d q=true) : degreeOK n d (reduce p)=true := by
  apply List.all_eq_true.mpr
  intro t ht
  have fit := fits_reduce hp t ht
  have equiv : Equivalent n (reduce p) q := fun a al =>
    (odd_reduce a p).trans (e a al)
  have coeff := equivalent_coeff (fits_reduce hp) hq equiv t.1 fit
  rw [coefficient_unique (reduce_unique p) ht,reduce_one ht,odd_one] at coeff
  have present : ∃ u∈q,u.1=t.1 := by
    apply Classical.byContradiction
    intro no
    have absent : ∀ u∈q,u.1≠t.1 := fun u hu eq => no ⟨u,hu,eq⟩
    rw [coefficient_absent absent,odd_zero] at coeff
    contradiction
  obtain ⟨u,hu,eq⟩ := present
  have w := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h u hu)).2
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr fit,by simpa [eq] using w⟩

theorem reduced_constant {n : Nat} {p : Poly} (hp : Fits n p)
    (e : Equivalent n p (constant n 1)) : reduce p=constant n 1 := by
  have eqv : Equivalent n (reduce p) (constant n 1) :=
    fun a al => (odd_reduce a p).trans (e a al)
  have fit := fits_reduce hp
  have coeff := equivalent_coeff fit (fits_constant n 1) eqv (List.replicate n false) (by simp)
  have cv : coefficient (List.replicate n false) (constant n 1)=1 := by simp [constant,coefficient]
  rw [cv,odd_one] at coeff
  have present : ∃ t∈reduce p,t.1=List.replicate n false := by
    apply Classical.byContradiction
    intro no
    have absent : ∀ t∈reduce p,t.1≠List.replicate n false := fun t ht eq => no ⟨t,ht,eq⟩
    rw [coefficient_absent absent,odd_zero] at coeff
    contradiction
  have all (t : Term) (ht : t∈reduce p) : t=(List.replicate n false,1) := by
    have c := equivalent_coeff fit (fits_constant n 1) eqv t.1 (fit t ht)
    rw [coefficient_unique (reduce_unique p) ht,reduce_one ht,odd_one] at c
    by_cases same : t.1=List.replicate n false
    · exact Prod.ext same (reduce_one ht)
    · have z : coefficient t.1 (constant n 1)=0 := by simp [constant,coefficient,Ne.symm same]
      rw [z,odd_zero] at c
      contradiction
  cases h : reduce p with
  | nil => simp [h] at present
  | cons t ts =>
    have he := all t (by simp [h])
    have empty : ts=[] := by
      cases ht : ts with
      | nil => rfl
      | cons u us =>
        have ue := all u (by simp [h,ht])
        have nd := reduce_unique p
        rw [h,ht] at nd
        have ne := (List.pairwise_cons.mp nd).1 u (by simp)
        rw [he,ue] at ne
        contradiction
    simp [he,empty,constant]

end PvsNP.CNF.BooleanPolynomial.Calculus
