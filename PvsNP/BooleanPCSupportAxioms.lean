import PvsNP.BooleanPCSupportPeel

/-! Nontriviality and axiom membership for maximal relevant
supports, and restriction of irrelevant variables from a local
ideal representative. These are prerequisites for the dynamic
semisimplicity argument, not a claim that it is already proved. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

theorem support_empty {n r a b : Nat} {f : Formula} {s : List Nat}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a)
    (h : MaximalSupport f r [] s) : s=[] := by
  have no : boundaryList n f s=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    exact List.not_mem_nil (h.1.2 x (mem_boundary.mp hx).2)
  have e := ex s h.1.1
  rw [no] at e
  simp at e
  have z : s.length=0 := by
    cases s with
    | nil => rfl
    | cons x xs =>
      have lt : 0<a*((x::xs).length) := Nat.mul_pos apos (by simp)
      omega
  exact List.length_eq_zero_iff.mp z

theorem support_axiom {n r : Nat} {f : Formula} {j : Nat} {s : List Nat}
    (bd : BooleanPolynomial.Bounded n f) (hj : j<f.length) (rpos : 0<r)
    (h : MaximalSupport f r (maskVariables (hyperKey n (clauseAt f j))) s) :
    j∈s := by
  have rel : Relevant f r (maskVariables (hyperKey n (clauseAt f j))) [j] := by
    refine ⟨⟨by simp,by simp [hj],by simp; omega⟩,?_⟩
    intro x b
    obtain ⟨i,hi,occ,_⟩ := b
    have e : i=j := by simpa using hi
    subst i
    have lt := occurs_bounded bd hj occ
    obtain ⟨l,hl,eq⟩ := occ
    apply mask_variables_mem.mpr
    refine ⟨by simpa [hyperKey,index_mask_length] using lt,?_⟩
    unfold hyperKey
    rw [index_mask_value lt]
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨l,hl,eq⟩)
  exact h.2 [j] rel (by simp)

def UsesVariable (p : Poly) (i : Nat) : Prop := ∃ t∈p,value t.1 i=true

theorem restrict_avoids (p : Poly) (i : Nat) (b : Bool) :
    ¬ UsesVariable (restrictPoly i b p) i := by
  rintro ⟨t,ht,e⟩
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  change value (u.1.set i false) i=true at e
  rw [cleared_value] at e
  contradiction

theorem restrict_preserves_absence {p : Poly} {i j : Nat} {b : Bool}
    (no : ¬ UsesVariable p j) : ¬ UsesVariable (restrictPoly i b p) j := by
  by_cases same : i=j
  · subst j
    exact restrict_avoids _ _ _
  · rintro ⟨t,ht,e⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    change value (u.1.set i false) j=true at e
    rw [set_other same] at e
    exact no ⟨u,(List.mem_filter.mp hu).1,e⟩

theorem restrict_vanish_away {n : Nat} {f : Formula} {p : Poly} {i : Nat}
    (fit : Fits n p) (hi : i<n) (away : Avoids i f) (h : Vanishes n f p) :
    Vanishes n f (restrictPoly i false p) := by
  intro a al sat
  rw [eval_restrict fit al hi]
  exact h _ (by simp [al]) (by simpa [formula_set_away _ _ _ _ away] using sat)

def trim (xs : List Nat) (p : Poly) : Poly :=
  xs.foldl (fun q i => restrictPoly i false q) p

theorem trim_absence {xs : List Nat} {p : Poly} {i : Nat} (h : ¬ UsesVariable p i) :
    ¬ UsesVariable (trim xs p) i := by
  induction xs generalizing p with
  | nil => exact h
  | cons j xs ih =>
    exact ih (restrict_preserves_absence (i := j) (b := false) h)

theorem trim_selected {xs : List Nat} {p : Poly} {i : Nat} (hi : i∈xs) :
    ¬ UsesVariable (trim xs p) i := by
  induction xs generalizing p with
  | nil => contradiction
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact trim_absence (xs := xs) (p := restrictPoly i false p) (restrict_avoids p i false)
    · exact ih hi

theorem trim_spec {n : Nat} {s : Bits} {f : Formula} (xs : List Nat)
    (safe : ∀ i∈xs,i<n ∧ value s i=false ∧ Avoids i f)
    {p : Poly} (cap : degreeOK n (weight s) p=true) (h : Vanishes n f p) :
    degreeOK n (weight s) (trim xs p)=true ∧
      coefficient s (trim xs p)=coefficient s p ∧
      Vanishes n f (trim xs p) ∧ TopZeros (weight s) p (trim xs p) := by
  induction xs generalizing p with
  | nil => exact ⟨cap,rfl,h,fun _ _ z => z⟩
  | cons i xs ih =>
    obtain ⟨lt,absent,away⟩ := safe i (by simp)
    let q := restrictPoly i false p
    have qc := restrict_cap cap i false
    have eq : coefficient s q=coefficient s p :=
      restrict_top_coefficient absent (degreeOK_iff.mp cap).2 false
    have qv := restrict_vanish_away (degreeOK_fits cap) lt away h
    obtain ⟨rc,re,rv,rz⟩ := ih (fun i hi => safe i (by simp [hi])) qc qv
    exact ⟨rc,re.trans eq,rv,top_zeros_trans (top_zeros_restrict cap i false) rz⟩

noncomputable def irrelevant (n : Nat) (s : Bits) (f : Formula) : List Nat := by
  classical
  exact (List.range n).filter fun i => decide (value s i=false ∧ Avoids i f)

theorem mem_irrelevant {n : Nat} {s : Bits} {f : Formula} {i : Nat} :
    i∈irrelevant n s f ↔ i<n ∧ value s i=false ∧ Avoids i f := by
  classical
  simp [irrelevant]

/-- Remove all coordinates which are absent both from the leader
and from every clause in the chosen ideal. No new nonzero
top-layer coefficient is introduced. -/
theorem local_representative {n : Nat} {s : Bits} {f : Formula} {p : Poly}
    (bd : BooleanPolynomial.Bounded n f) (cap : degreeOK n (weight s) p=true)
    (h : Ideal n f p) :
    ∃ q : Poly,degreeOK n (weight s) q=true ∧ coefficient s q=coefficient s p ∧
      Ideal n f q ∧ TopZeros (weight s) p q ∧
      ∀ i<n,UsesVariable q i → value s i=true ∨ ¬ Avoids i f := by
  let xs := irrelevant n s f
  let q := trim xs p
  obtain ⟨qc,eq,v,z⟩ := trim_spec xs (fun _ hi => mem_irrelevant.mp hi) cap (ideal_vanish bd h)
  refine ⟨q,qc,eq,vanish_ideal bd (degreeOK_fits qc) v,z,?_⟩
  intro i hi uses
  by_cases bit : value s i=true
  · exact Or.inl bit
  · exact Or.inr (fun avoid => trim_selected (xs := xs) (p := p)
        (mem_irrelevant.mpr ⟨hi,Bool.eq_false_iff.mpr bit,avoid⟩) uses)

theorem reduced_local_representative {n r : Nat} {f : Formula} {s : Bits} {T A : List Nat} {p : Poly}
    (bd : BooleanPolynomial.Bounded n f) (len : s.length=n)
    (maxSupport : MaximalSupport f r (maskVariables s) T) (small : SmallSet f r A)
    (inc : T⊆A) (cap : degreeOK n (weight s) p=true) (h : Ideal n (selectedFormula f A) p) :
    ∃ q : Poly,degreeOK n (weight s) q=true ∧ coefficient s q=coefficient s p ∧
      Ideal n (selectedFormula f T) q ∧ TopZeros (weight s) p q ∧
      ∀ i<n,UsesVariable q i → value s i=true ∨ ¬ Avoids i (selectedFormula f T) := by
  obtain ⟨r,rc,re,ri,rz⟩ := support_ideal_reduce bd len maxSupport small inc cap h
  obtain ⟨q,qc,qe,qi,qz,uses⟩ := local_representative
    (selected_bounded bd maxSupport.1.1.2.1) rc ri
  exact ⟨q,qc,qe.trans re,qi,top_zeros_trans rz qz,uses⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
