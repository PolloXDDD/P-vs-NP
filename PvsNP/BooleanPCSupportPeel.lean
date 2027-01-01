import PvsNP.BooleanPCSupport

/-! Local ideal reduction to a maximal relevant support: if an
offered small clause set contains the support but exceeds it,
an exposed variable outside the leading monomial can be fixed.
Iterating removes the excess while preserving its top coefficient.
This formalizes a local ingredient, not yet the full dynamic
semisimplicity argument of the expansion lower bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

def maskVariables (s : Bits) : List Nat := (List.range s.length).filter (value s)

theorem mask_variables_length (s : Bits) : (maskVariables s).length=weight s := by
  unfold maskVariables
  rw [←weight_map]
  exact congrArg weight (read_value_word (r := s) rfl)

theorem mask_variables_mem {s : Bits} {i : Nat} :
    i∈maskVariables s ↔ i<s.length ∧ value s i=true := by
  simp [maskVariables]

def selectedFormula (f : Formula) (s : List Nat) : Formula := s.map (clauseAt f)

theorem clause_at_mem {f : Formula} {j : Nat} (hj : j<f.length) : clauseAt f j∈f := by
  unfold clauseAt
  rw [List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

theorem occurs_bounded {n : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f)
    {j x : Nat} (hj : j<f.length) (h : Occurs f j x) : x<n := by
  obtain ⟨l,hl,rfl⟩ := h
  exact bd _ (clause_at_mem hj) l hl

theorem selected_bounded {n : Nat} {f : Formula} {s : List Nat}
    (bd : BooleanPolynomial.Bounded n f) (inRange : ∀ i∈s,i<f.length) :
    BooleanPolynomial.Bounded n (selectedFormula f s) := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  exact bd _ (clause_at_mem (inRange i hi))

theorem selected_sat_mono {f : Formula} {s t : List Nat} {a : Bits}
    (inc : s⊆t) (sat : formulaSat a (selectedFormula f t)=true) :
    formulaSat a (selectedFormula f s)=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  exact List.all_eq_true.mp sat _ (List.mem_map.mpr ⟨i,inc hi,rfl⟩)

theorem vanish_mono_selected {n : Nat} {p : Poly} {f : Formula} {s t : List Nat}
    (inc : s⊆t) (h : Vanishes n (selectedFormula f s) p) :
    Vanishes n (selectedFormula f t) p :=
  fun a al sat => h a al (selected_sat_mono inc sat)

/-- A singleton boundary witness in an indexed clause set can be
used to restrict the polynomial, and the remaining indexed set
is exactly the old set with one position erased. -/
theorem boundary_erase {n : Nat} {f : Formula} {A : List Nat} {j x : Nat} {p : Poly}
    (bd : BooleanPolynomial.Bounded n f) (nd : A.Nodup)
    (inRange : ∀ i∈A,i<f.length) (hj : j∈A)
    (occ : Occurs f j x) (unique : ∀ i∈A,Occurs f i x → i=j)
    (fit : Fits n p) (vanish : Vanishes n (selectedFormula f A) p) :
    ∃ b : Bool,Vanishes n (selectedFormula f (A.erase j)) (restrictPoly x b p) := by
  obtain ⟨l,hl,eq⟩ := occ
  have lt : l.index<n := bd _ (clause_at_mem (inRange j hj)) l hl
  obtain ⟨pre,post,split⟩ := List.mem_iff_append.mp hj
  rw [split] at nd vanish unique
  have jpre : j∉pre := by
    obtain ⟨_,_,disj⟩ := List.nodup_append.mp nd
    intro h
    exact disj j h j (by simp) rfl
  have jpost : j∉post := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have vanish' : Vanishes n
      (selectedFormula f pre++clauseAt f j::selectedFormula f post) p := by
    simpa [selectedFormula,List.map_append] using vanish
  have away : Avoids l.index (selectedFormula f pre++selectedFormula f post) := by
    intro c hc v hv e
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      have bad := unique i (List.mem_append_left _ hi) ⟨v,hv,e.trans eq⟩
      exact jpre (bad ▸ hi)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      have bad := unique i (List.mem_append_right _ (by simp [hi])) ⟨v,hv,e.trans eq⟩
      exact jpost (bad ▸ hi)
  have step := private_clause_vanish fit lt hl away vanish'
  refine ⟨l.positive,?_⟩
  rw [split,List.erase_append_right (j::post) jpre,List.erase_cons_head,←eq]
  simpa [selectedFormula,List.map_append] using step

theorem support_vanish_reduce {n r : Nat} {f : Formula} {s : Bits} {T A : List Nat} {p : Poly}
    (bd : BooleanPolynomial.Bounded n f) (len : s.length=n)
    (maxSupport : MaximalSupport f r (maskVariables s) T)
    (small : SmallSet f r A) (inc : T⊆A)
    (cap : degreeOK n (weight s) p=true) (vanish : Vanishes n (selectedFormula f A) p) :
    ∃ q : Poly,degreeOK n (weight s) q=true ∧ coefficient s q=coefficient s p ∧
      Vanishes n (selectedFormula f T) q ∧ TopZeros (weight s) p q := by
  classical
  by_cases sub : A⊆T
  · exact ⟨p,cap,rfl,vanish_mono_selected sub vanish,fun _ _ h => h⟩
  · have bad : ¬ Relevant f r (maskVariables s) A := fun h => sub (maxSupport.2 A h)
    have boundary : ∃ x,BoundaryVar f A x ∧ x∉maskVariables s := by
      apply Classical.byContradiction
      intro none
      apply bad
      refine ⟨small,?_⟩
      intro x hx
      apply Classical.byContradiction
      intro absent
      exact none ⟨x,hx,absent⟩
    obtain ⟨x,⟨j,hj,occ,unique⟩,outside⟩ := boundary
    have xl := occurs_bounded bd (small.2.1 j hj) occ
    have absent : value s x=false := by
      cases b : value s x
      · rfl
      · exact False.elim (outside (mask_variables_mem.mpr ⟨by omega,b⟩))
    have jnot : j∉T := by
      intro h
      exact outside (maxSupport.1.2 x ⟨j,h,occ,fun i hi => unique i (inc hi)⟩)
    obtain ⟨b,v⟩ := boundary_erase bd small.1 small.2.1 hj occ unique (degreeOK_fits cap) vanish
    let q := restrictPoly x b p
    have qc : degreeOK n (weight s) q=true := restrict_cap cap _ _
    have eq : coefficient s q=coefficient s p :=
      restrict_top_coefficient absent (degreeOK_iff.mp cap).2 b
    have less : (A.erase j).length<A.length := by
      rw [List.length_erase_of_mem hj]
      have hpos := List.length_pos_of_mem hj
      omega
    have sm : SmallSet f r (A.erase j) :=
      ⟨small.1.erase _,fun i hi => small.2.1 i (List.mem_of_mem_erase hi),
        Nat.le_trans (Nat.le_of_lt less) small.2.2⟩
    have inc' : T⊆A.erase j := by
      intro i hi
      have ne : i≠j := fun e => jnot (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (inc hi)
    obtain ⟨result,rc,re,rv,rz⟩ := support_vanish_reduce bd len maxSupport sm inc' qc v
    exact ⟨result,rc,re.trans eq,rv,top_zeros_trans (top_zeros_restrict cap x b) rz⟩
termination_by A.length

theorem support_ideal_reduce {n r : Nat} {f : Formula} {s : Bits} {T A : List Nat} {p : Poly}
    (bd : BooleanPolynomial.Bounded n f) (len : s.length=n)
    (maxSupport : MaximalSupport f r (maskVariables s) T)
    (small : SmallSet f r A) (inc : T⊆A)
    (cap : degreeOK n (weight s) p=true) (h : Ideal n (selectedFormula f A) p) :
    ∃ q : Poly,degreeOK n (weight s) q=true ∧ coefficient s q=coefficient s p ∧
      Ideal n (selectedFormula f T) q ∧ TopZeros (weight s) p q := by
  have va := ideal_vanish (selected_bounded bd small.2.1) h
  obtain ⟨q,qc,eq,v,z⟩ := support_vanish_reduce bd len maxSupport small inc cap va
  exact ⟨q,qc,eq,vanish_ideal (selected_bounded bd maxSupport.1.1.2.1)
    (degreeOK_fits qc) v,z⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
