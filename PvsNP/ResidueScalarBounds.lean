import PvsNP.ResidueSplitBounds

/-! Values of every factor produced by the optimized contraction
stay within the chosen residue range. Products used by the proof
are semantic objects, not the arithmetic executed by the solver. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable
open BooleanPolynomial (residueProduct_range)
open BooleanPolynomial.ModulusCover (smallModulus small_modulus_pos small_modulus_bound)

def Reduced (p : Int) (t : Factor) : Prop := ∀ a,0≤t.value a ∧ t.value a<p
def AllReduced (p : Int) (fs : List Factor) : Prop := ∀ t∈fs,Reduced p t

theorem remainder_range {p : Int} (hp : 0<p) (v : Int) : 0≤v%p ∧ v%p<p :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩

theorem project_reduced {p : Int} (hp : 0<p) (x : Nat) (fs : List Factor) :
    Reduced p (project p x fs) := by
  intro a
  rw [project_exact]
  exact remainder_range hp _

theorem shrink_reduced {p : Int} {t : Factor} (h : Reduced p t) : Reduced p (shrink t) := by
  intro a
  rw [shrink_exact]
  exact h a

theorem left_reduced {p : Int} (hp : 0<p) (x : Nat) (t : Factor) (base : Assignment) :
    Reduced p (leftSlice p x t base) := by
  intro a
  rw [left_slice_exact]
  exact remainder_range hp _

theorem right_reduced {p : Int} (hp : 0<p) (x : Nat) (t : Factor) (base : Assignment) (q : Int) :
    Reduced p (rightSlice p x t base q) := by
  intro a
  rw [right_slice_exact]
  exact remainder_range hp _

theorem split_one_reduced {p : Int} (hp : 0<p) {x : Nat} {t l r : Factor}
    (h : splitOne p x t=some (l,r)) : Reduced p l ∧ Reduced p r := by
  unfold splitOne at h
  cases e : (pivotCandidates p t).find? (fun k =>
      (k.2*t.value (InterfaceTable.decode t.scope k.1))%p==1%p) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨w,q⟩ := z
    simp only [e] at h
    split at h
    next yes =>
      have eq := Option.some.inj h
      cases eq
      exact ⟨left_reduced hp x t (InterfaceTable.decode t.scope w),right_reduced hp x t (InterfaceTable.decode t.scope w) q⟩
    next => contradiction

theorem peel_reduced {p : Int} (hp : 0<p) (xs : List Nat) {t : Factor}
    (h : Reduced p t) : AllReduced p (peel p xs t) := by
  induction xs generalizing t with
  | nil =>
    intro u hu
    simp [peel] at hu
    subst u
    exact h
  | cons x xs ih =>
    intro u hu
    unfold peel at hu
    cases e : splitOne p x t with
    | none => rw [e] at hu; exact ih h u hu
    | some z =>
      obtain ⟨l,r⟩ := z
      rw [e] at hu
      obtain ⟨hl,hr⟩ := split_one_reduced hp e
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hl
      · exact ih hr u hu

theorem step_split_reduced {p : Int} (hp : 0<p) (x : Nat) {fs : List Factor}
    (h : AllReduced p fs) : AllReduced p (stepSplit p x fs) := by
  intro t ht
  rcases List.mem_append.mp ht with hm | ho
  · exact peel_reduced hp _ (shrink_reduced (project_reduced hp x (bucket x fs))) t hm
  · exact h t (List.mem_filter.mp ho).1

theorem compile_reduced {p : Int} (hp : 1<p) (f : Formula) :
    AllReduced p (compile f) := by
  intro t ht a
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  rw [clause_factor_exact]
  unfold DecisionDiagram.Branching.CoverTable.Signed.indicator
  split <;> omega

theorem eliminate_split_reduced {p : Int} (hp : 0<p) (xs : List Nat) {fs : List Factor}
    (h : AllReduced p fs) : AllReduced p (eliminateSplit p xs fs) := by
  induction xs generalizing fs with
  | nil => exact h
  | cons x xs ih => exact ih (step_split_reduced hp x h)

theorem small_eliminate_values {n i : Nat} (hi : i≤n) (xs : List Nat) (f : Formula)
    {t : Factor} (ht : t∈eliminateSplit (smallModulus n i) xs (compile f)) (a : Assignment) :
    0≤t.value a ∧ t.value a<4*(↑n : Int)+3 := by
  have hp : 1<smallModulus n i := by unfold smallModulus; omega
  have h := eliminate_split_reduced (small_modulus_pos n i) xs (compile_reduced hp f) t ht a
  exact ⟨h.1,Int.lt_of_lt_of_le h.2 (small_modulus_bound hi)⟩

theorem mod_product_range {p : Int} (hp : 0<p) (fs : List Factor) (a : Assignment) :
    0≤modProduct p fs a ∧ modProduct p fs a<p := residueProduct_range hp _

end PvsNP.CNF.ResidueTable
