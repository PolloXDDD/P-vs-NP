import PvsNP.BooleanPCMonomialOrder

/-! Local Boolean ideals as finite F₂ coefficient subspaces.
The reduction chosen by the abstract triangular construction
is represented by a square-free polynomial, and its pivot status
is preserved by the maximal-support peeling argument. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Triangular (Vector Below Pivot Reduced)
open ParityProjection (value)

theorem fits_append' {n : Nat} {p q : Poly} (hp : Fits n p) (hq : Fits n q) :
    Fits n (p++q) := fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)

theorem vanish_append {n : Nat} {f : Formula} {p q : Poly}
    (hp : Vanishes n f p) (hq : Vanishes n f q) : Vanishes n f (p++q) := by
  intro a al sat
  rw [eval_append,odd_add,hp a al sat,hq a al sat]
  rfl

def idealSpace (n : Nat) (f : Formula) : Triangular.Space where
  mem v := ∃ p : Poly,Fits n p ∧ Vanishes n f p ∧ coord n p=v
  zero_mem := ⟨[],by simp [Fits],fun _ _ _ => rfl,coord_nil n⟩
  add_mem := by
    rintro p q ⟨a,af,av,rfl⟩ ⟨b,bf,bv,rfl⟩
    exact ⟨a++b,fits_append' af bf,vanish_append av bv,coord_append n a b⟩

theorem ideal_space_mono {n : Nat} {f g : Formula} (inc : f⊆g) :
    ∀ v,(idealSpace n f).mem v → (idealSpace n g).mem v := by
  rintro v ⟨p,pf,pv,rfl⟩
  exact ⟨p,pf,fun a al sat => pv a al (List.all_eq_true.mpr (fun c hc => List.all_eq_true.mp sat c (inc hc))),rfl⟩

theorem ideal_space_selected {n : Nat} {f : Formula} {T A : List Nat} (inc : T⊆A) :
    ∀ v,(idealSpace n (selectedFormula f T)).mem v → (idealSpace n (selectedFormula f A)).mem v := by
  rintro v ⟨p,pf,pv,rfl⟩
  exact ⟨p,pf,vanish_mono_selected inc pv,rfl⟩

/-- The normal form is a genuine finite polynomial, not an
arbitrary point in the infinite ambient function space. -/
theorem normal_has_poly {n : Nat} {f : Formula} {p : Poly} (pf : Fits n p) (k : Nat) :
    ∃ q : Poly,Fits n q ∧ coord n q=Triangular.normal (idealSpace n f) k (coord n p) := by
  obtain ⟨v,vf,_,eq⟩ := Triangular.normal_diff (idealSpace n f) k (coord n p)
  refine ⟨p++v,fits_append' pf vf,?_⟩
  rw [coord_append,eq,Triangular.cancel]

theorem normal_has_cap {n d : Nat} {f : Formula} {p : Poly} (cap : degreeOK n d p=true)
    (k : Nat) : ∃ q : Poly,degreeOK n d q=true ∧
      coord n q=Triangular.normal (idealSpace n f) k (coord n p) := by
  obtain ⟨q,qf,eq⟩ := normal_has_poly (degreeOK_fits cap) (f := f) k
  have b : Below (degreePrefix n d) (coord n q) := by
    rw [eq]
    exact Triangular.normal_prefix (coord_degree cap)
  exact ⟨reduce q,reduce_from_prefix qf b,(coord_equiv (fits_reduce qf) qf (reduce_equiv n q)).trans eq⟩

/-- A pivot can be represented by a polynomial with no term of
higher degree than its leading monomial, even if the original
representation contained cancelling high-degree terms. -/
theorem ideal_pivot_rep {n : Nat} {s : Bits} {f : Formula} (sl : s.length=n)
    (h : Pivot (idealSpace n f) (monomialRank n s)) :
    ∃ p : Poly,degreeOK n (weight s) p=true ∧ Vanishes n f p ∧
      coord n p (monomialRank n s)=true ∧ Below (monomialRank n s+1) (coord n p) := by
  obtain ⟨v,⟨p,pf,pv,eq⟩,lead,small⟩ := h
  have eq' := coord_equiv (fits_reduce pf) pf (reduce_equiv n p)
  have pb : Below (degreePrefix n (weight s)) (coord n p) := by
    rw [eq]
    exact Triangular.below_mono small (Nat.succ_le_of_lt (rank_bound sl))
  refine ⟨reduce p,reduce_from_prefix pf pb,?_,?_,?_⟩
  · intro a al sat
    rw [reduce_equiv n p a al]
    exact pv a al sat
  · rw [eq',eq]
    exact lead
  · rw [eq',eq]
    exact small

theorem top_zeros_preserve_prefix {n : Nat} {s : Bits} {p q : Poly}
    (_sl : s.length=n) (qc : degreeOK n (weight s) q=true)
    (b : Below (monomialRank n s+1) (coord n p)) (z : TopZeros (weight s) p q) :
    Below (monomialRank n s+1) (coord n q) := by
  intro i hi
  classical
  by_cases ex : ∃ t : Bits,t.length=n ∧ monomialRank n t=i
  · obtain ⟨t,tl,rfl⟩ := ex
    rw [coord_rank tl]
    by_cases w : weight t=weight s
    · apply z t w
      have h := b _ hi
      rwa [coord_rank tl] at h
    · have lt : weight s<weight t := by
        by_cases l : weight t<weight s
        · have e := rank_strict_degree tl l
          omega
        · omega
      have h := coord_degree qc (monomialRank n t) (Nat.le_of_not_gt
        (fun h => by have a := (rank_degree tl).mp h; omega))
      rwa [coord_rank tl] at h
  · exact coord_gap ex q

/-- The local peeling lemma preserves leading reducibility under
the degree-first order, not only a single top coefficient. -/
theorem support_pivot_iff {n r : Nat} {f : Formula} {s : Bits} {T A : List Nat}
    (bd : BooleanPolynomial.Bounded n f) (sl : s.length=n)
    (support : MaximalSupport f r (maskVariables s) T)
    (small : SmallSet f r A) (inc : T⊆A) :
    Pivot (idealSpace n (selectedFormula f A)) (monomialRank n s) ↔
      Pivot (idealSpace n (selectedFormula f T)) (monomialRank n s) := by
  constructor
  · intro h
    obtain ⟨p,pc,pv,lead,low⟩ := ideal_pivot_rep sl h
    obtain ⟨q,qc,eq,qv,z⟩ := support_vanish_reduce bd sl support small inc pc pv
    refine ⟨coord n q,⟨q,degreeOK_fits qc,qv,rfl⟩,?_,top_zeros_preserve_prefix sl qc low z⟩
    rw [coord_rank sl,eq,←coord_rank sl]
    exact lead
  · rintro ⟨v,vm,lead,low⟩
    exact ⟨v,ideal_space_selected inc v vm,lead,low⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
