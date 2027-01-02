import PvsNP.ResolutionMonomialAppend

/-! The actual raw multiplication by varPoly retains one term per
original term and unions its mask with the singleton variable mask.
Connect the positional row alignments to appended AND support. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly Term mul mulTerm varPoly variableMask variable_mask_length)
open BooleanPolynomial.Degree (odd)
open DecisionDiagram.Branching.CoverTable (union)

def rawVarProduct (n i : Nat) (p : Poly) : Poly := mul p (varPoly n i)

def variableTerm (n i : Nat) (t : Term) : Term :=
  (union t.1 (variableMask n i),t.2)

theorem raw_var_map (n i : Nat) (p : Poly) :
    rawVarProduct n i p=p.map (variableTerm n i) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change [mulTerm t (variableMask n i,1)]++rawVarProduct n i ts=_
    rw [ih]
    simp [mulTerm,variableTerm]

theorem raw_var_length (n i : Nat) (p : Poly) : (rawVarProduct n i p).length=p.length := by
  rw [raw_var_map,List.length_map]

theorem raw_var_fits {n i : Nat} {p : Poly} (hp : BooleanPolynomial.Fits n p) :
    BooleanPolynomial.Fits n (rawVarProduct n i p) := by
  apply BooleanPolynomial.fits_mul hp
  intro t ht
  simp [varPoly] at ht
  subst t
  exact variable_mask_length _ _

theorem odd_var_map (n i : Nat) (p : Poly) :
    oddTerms (rawVarProduct n i p)=(oddTerms p).map (variableTerm n i) := by
  rw [raw_var_map]
  induction p with
  | nil => rfl
  | cons t ts ih =>
    unfold oddTerms at ih ⊢
    cases h : odd t.2 <;> simp [variableTerm,h,ih]

theorem aligned_factors_fit {n : Nat} {p : Poly} {xs : List MonomialPlan}
    (h : RowAlignment p xs) (fit : BooleanPolynomial.Fits n p) :
    ∀ m∈xs,∀ b∈m.factors,b<n := by
  intro m hm b hb
  have e : m.support∈xs.map MonomialPlan.support := List.mem_map.mpr ⟨m,hm,rfl⟩
  rw [h] at e
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp e
  have bmem : b∈m.support := (normalize_and_mem m.factors b).mpr hb
  rw [← eq] at bmem
  have hi := (mask_factors_bounds bmem).2
  rw [fit t (List.mem_filter.mp ht).1] at hi
  omega

def AppendedSupports (i : Nat) : List MonomialPlan→List MonomialPlan→Prop
  | [],[] => True
  | a::as,b::bs => normalizeFactors false (a.factors++[i])=b.support ∧ AppendedSupports i as bs
  | _,_ => False

theorem appended_supports_of_map {n i : Nat} {ts : Poly} {xs ys : List MonomialPlan}
    (lt : i<n) (fit : BooleanPolynomial.Fits n ts)
    (hx : xs.map MonomialPlan.support=ts.map (fun t => maskFactors 0 t.1))
    (hy : ys.map MonomialPlan.support=ts.map (fun t => maskFactors 0 (union t.1 (variableMask n i)))) :
    AppendedSupports i xs ys := by
  induction ts generalizing xs ys with
  | nil =>
    cases xs <;> cases ys <;> simp_all [AppendedSupports]
  | cons t ts ih =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      cases ys with
      | nil => simp at hy
      | cons b bs =>
        obtain ⟨ha,healthA⟩ := List.cons.inj hx
        obtain ⟨hb,healthB⟩ := List.cons.inj hy
        have e := appended_support_union (fit t (by simp)) lt ha
        exact ⟨e.trans hb.symm,ih (fun v hv => fit v (by simp [hv])) healthA healthB⟩

theorem aligned_appended_supports {n i : Nat} {p : Poly} {xs ys : List MonomialPlan}
    (lt : i<n) (fit : BooleanPolynomial.Fits n p)
    (hx : RowAlignment p xs) (hy : RowAlignment (rawVarProduct n i p) ys) :
    AppendedSupports i xs ys := by
  unfold RowAlignment at hy
  rw [odd_var_map,List.map_map] at hy
  exact appended_supports_of_map lt (fun t ht => fit t (List.mem_filter.mp ht).1) hx hy

theorem monomial_valid_mono {db : Formula} {a b : Nat} {m : MonomialPlan}
    (h : m.Valid db a) (le : a≤b) : m.Valid db b :=
  ⟨Nat.le_trans h.1 le,h.2⟩

end PvsNP.CNF.ResolutionProof
