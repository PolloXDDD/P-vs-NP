import PvsNP.BooleanPCIdealSpace

/-! Local normal forms use only the original monomial and variables
occurring in its support clauses. This yields agreement of the
local remainder with every larger small clause ideal containing
the support. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Triangular (Below Pivot Allowed Reduced)
open ParityProjection (value)

def localVariables (f : Formula) (T : List Nat) (s t : Bits) : Prop :=
  ∀ i∈maskVariables t,i∈maskVariables s ∨ InObjects f T i

def localCoordinates (n : Nat) (f : Formula) (T : List Nat) (s : Bits) (j : Nat) : Prop :=
  ∃ t : Bits,t.length=n ∧ monomialRank n t=j ∧
    monomialRank n t≤monomialRank n s ∧ localVariables f T s t

theorem variable_in_objects {f : Formula} {T : List Nat} {i : Nat}
    (h : ¬ Avoids i (selectedFormula f T)) : InObjects f T i := by
  apply Classical.byContradiction
  intro no
  apply h
  intro c hc l hl eq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  exact no ⟨j,hj,l,hl,eq⟩

theorem coord_present {n : Nat} {p : Poly} {j : Nat} (h : coord n p j=true) :
    ∃ t : Bits,t.length=n ∧ monomialRank n t=j ∧ ∃ u∈p,u.1=t := by
  classical
  by_cases ex : ∃ t : Bits,t.length=n ∧ monomialRank n t=j
  · obtain ⟨t,tl,rfl⟩ := ex
    refine ⟨t,tl,rfl,?_⟩
    apply Classical.byContradiction
    intro no
    have absent : ∀ u∈p,u.1≠t := fun u hu eq => no ⟨u,hu,eq⟩
    rw [coord_rank tl,coefficient_absent absent,odd_zero] at h
    contradiction
  · rw [coord_gap ex] at h
    contradiction

theorem local_coordinates_closed {n : Nat} {f : Formula} {T : List Nat} {s : Bits}
    (bd : BooleanPolynomial.Bounded n f) (tr : ∀ j∈T,j<f.length) :
    Triangular.PivotClosed (idealSpace n (selectedFormula f T)) (localCoordinates n f T s) := by
  intro j hj hp
  obtain ⟨t,tl,rfl,rank,vars⟩ := hj
  obtain ⟨p,pc,pv,pl,pb⟩ := ideal_pivot_rep tl hp
  have tbd := selected_bounded bd tr
  obtain ⟨q,qc,eq,qi,z,uses⟩ := local_representative tbd pc
    (vanish_ideal tbd (degreeOK_fits pc) pv)
  have qb := top_zeros_preserve_prefix tl qc pb z
  refine ⟨coord n q,⟨q,degreeOK_fits qc,ideal_vanish tbd qi,rfl⟩,?_,qb,?_⟩
  · rw [coord_rank tl,eq,←coord_rank tl]
    exact pl
  · intro k hk
    obtain ⟨u,ul,rfl,v,hv,ve⟩ := coord_present hk
    have le : monomialRank n u≤monomialRank n t := by
      by_cases h : monomialRank n t+1≤monomialRank n u
      · rw [qb _ h] at hk
        contradiction
      · omega
    refine ⟨u,ul,rfl,Nat.le_trans le rank,?_⟩
    intro i hi
    obtain ⟨il,bit⟩ := mask_variables_mem.mp hi
    have il' : i<n := by omega
    have use : UsesVariable q i := ⟨v,hv,by simpa [ve] using bit⟩
    rcases uses i il' use with b|away
    · exact vars i (mask_variables_mem.mpr ⟨by omega,b⟩)
    · exact Or.inr (variable_in_objects away)

def monomial (s : Bits) : Poly := [(s,1)]

theorem monomial_fit {n : Nat} {s : Bits} (sl : s.length=n) : Fits n (monomial s) := by
  intro t ht
  have e : t=(s,1) := by simpa [monomial] using ht
  simpa [e] using sl

theorem monomial_allowed (n : Nat) (f : Formula) (T : List Nat) (s : Bits) (sl : s.length=n) :
    Allowed (localCoordinates n f T s) (coord n (monomial s)) := by
  intro j hj
  obtain ⟨t,tl,rfl,u,hu,eq⟩ := coord_present hj
  have e : u=(s,1) := by simpa [monomial] using hu
  have same : t=s := eq.symm.trans (congrArg Prod.fst e)
  rw [same]
  exact ⟨s,sl,rfl,Nat.le_refl _,fun _ h => Or.inl h⟩

theorem monomial_below {n : Nat} {s : Bits} (_sl : s.length=n) :
    Below (monomialRank n s+1) (coord n (monomial s)) := by
  intro i hi
  cases h : coord n (monomial s) i
  · rfl
  · obtain ⟨t,tl,eq,u,hu,ue⟩ := coord_present h
    have e : u=(s,1) := by simpa [monomial] using hu
    have same : t=s := ue.symm.trans (congrArg Prod.fst e)
    rw [same] at eq
    omega

theorem local_normal_allowed {n k : Nat} {f : Formula} {T : List Nat} {s : Bits}
    (bd : BooleanPolynomial.Bounded n f) (tr : ∀ j∈T,j<f.length) (sl : s.length=n)
    (bound : monomialRank n s<k) :
    Allowed (localCoordinates n f T s)
      (Triangular.normal (idealSpace n (selectedFormula f T)) k (coord n (monomial s))) :=
  Triangular.normal_allowed (local_coordinates_closed bd tr)
    (Triangular.below_mono (monomial_below sl) (by omega)) (monomial_allowed n f T s sl)

/-- The defining local-to-global agreement: for a small set A
containing the maximal support of s, its ordinary ideal normal
form on s equals the ordinary normal form under that support.
Only monomials of degree at most D are used. -/
theorem local_normal_agreement {n r a b D k : Nat} {f : Formula} {s : Bits} {T A : List Nat}
    (bd : BooleanPolynomial.Bounded n f) (ex : BoundaryExpansion n f r a b)
    (apos : 0<a) (budget : 2*b*D≤a*r)
    (sl : s.length=n) (deg : weight s≤D) (bound : monomialRank n s<k)
    (support : MaximalSupport f r (maskVariables s) T)
    (small : SmallSet f r A) (inc : T⊆A) :
    Triangular.normal (idealSpace n (selectedFormula f A)) k (coord n (monomial s)) =
      Triangular.normal (idealSpace n (selectedFormula f T)) k (coord n (monomial s)) := by
  have pb := Triangular.below_mono (monomial_below sl) (show monomialRank n s+1≤k by omega)
  apply Triangular.normal_nested pb (ideal_space_selected inc)
  intro j pivot
  let v := Triangular.normal (idealSpace n (selectedFormula f T)) k (coord n (monomial s))
  change v j=false
  cases bit : v j
  · rfl
  · have allowed := local_normal_allowed bd support.1.1.2.1 sl bound
    obtain ⟨t,tl,eq,rank,vars⟩ := allowed j bit
    have td : weight t≤D := by
      by_cases h : weight s<weight t
      · have e := rank_strict_degree sl h
        omega
      · omega
    have tv : (maskVariables t).length≤D := by simpa [mask_variables_length] using td
    have sv : (maskVariables s).length≤D := by simpa [mask_variables_length] using deg
    obtain ⟨U,us⟩ := support_exists ex apos budget tv
    have ut := support_locality ex apos budget tv sv us support vars
    have ua : U⊆A := fun i hi => inc (ut hi)
    have pU : Pivot (idealSpace n (selectedFormula f U)) (monomialRank n t) :=
      (support_pivot_iff bd tl us small ua).mp (eq ▸ pivot)
    have pT : Pivot (idealSpace n (selectedFormula f T)) j := by
      rw [←eq]
      exact (support_pivot_iff bd tl us support.1.1 ut).mpr pU
    have red := Triangular.normal_reduced pb j pT
    change v j=false at red
    rw [red] at bit
    contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
