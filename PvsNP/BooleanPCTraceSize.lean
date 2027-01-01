import PvsNP.BooleanPCTraceRestriction

/-! Sparse size counts normalized monomial occurrences in stored
rows (not in a recursively unfolded derivation). A restriction can
only shrink supports and merge or delete their coefficients. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open FiniteSampling

def highTerms (b : Nat) (p : Poly) : Poly :=
  p.filter fun t => b≤weight t.1

def highCount (b : Nat) (rows : List Poly) : Nat :=
  (rows.map fun p => (highTerms b p).length).sum

def sparseSize (rows : List Poly) : Nat := (rows.map List.length).sum

def highAvoid (b i : Nat) (p : Poly) : Poly :=
  (highTerms b p).filter fun t => !value t.1 i

def highIncidence (b i : Nat) (rows : List Poly) : Nat :=
  (rows.map fun p => ((highTerms b p).filter fun t => value t.1 i).length).sum

theorem reduce_support_origin {p : Poly} {t : Term} (ht : t∈reduce p) :
    ∃ u∈p,t.1=u.1 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  obtain ⟨u,hu,e⟩ := merge_key (List.mem_filter.mp hv).1
  exact ⟨u,hu,e⟩

theorem high_restricted_le (b i : Nat) (v : Bool) (p : Poly) :
    (highTerms b (restricted i v p)).length≤(highTerms b p).length := by
  let result := (highTerms b (restricted i v p)).map Prod.fst
  let source := (highTerms b p).map fun t => t.1.set i false
  have nd : result.Nodup := by
    unfold result highTerms List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.filter _ (reduce_unique _)
  have sub : result⊆source := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨tm,th⟩ := List.mem_filter.mp ht
    obtain ⟨u,hu,e⟩ := reduce_support_origin tm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    have deg := clear_weight w.1 i
    have h : b≤weight w.1 := by
      have hh : b≤weight t.1 := of_decide_eq_true th
      change t.1=w.1.set i false at e
      rw [e] at hh
      omega
    exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨(List.mem_filter.mp hw).1,decide_eq_true h⟩,e.symm⟩
  simpa [result,source] using nd.length_le_of_subset sub

theorem high_restricted_zero_le (b i : Nat) (p : Poly) :
    (highTerms b (restricted i false p)).length≤(highAvoid b i p).length := by
  let result := (highTerms b (restricted i false p)).map Prod.fst
  let source := (highAvoid b i p).map fun t => t.1
  have nd : result.Nodup := by
    unfold result highTerms List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.filter _ (reduce_unique _)
  have sub : result⊆source := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨tm,th⟩ := List.mem_filter.mp ht
    obtain ⟨u,hu,e⟩ := reduce_support_origin tm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    obtain ⟨wm,absent⟩ := List.mem_filter.mp hw
    have no : value w.1 i=false := by simpa using absent
    change t.1=w.1.set i false at e
    rw [clear_of_false _ _ no] at e
    have h : b≤weight w.1 := by rw [←e]; exact of_decide_eq_true th
    exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨wm,decide_eq_true h⟩,by simp [no]⟩,e.symm⟩
  simpa [result,source] using nd.length_le_of_subset sub

theorem high_count_restrict (b i : Nat) (v : Bool) (rows : List Poly) :
    highCount b (restrictedRows i v rows)≤highCount b rows := by
  induction rows with
  | nil => simp [highCount,restrictedRows]
  | cons p ps ih =>
    have h := high_restricted_le b i v p
    simp only [highCount,restrictedRows,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem high_count_zero_drop (b i : Nat) (rows : List Poly) :
    highCount b (restrictedRows i false rows)+highIncidence b i rows≤highCount b rows := by
  induction rows with
  | nil => simp [highCount,highIncidence,restrictedRows]
  | cons p ps ih =>
    have h := high_restricted_zero_le b i p
    have eq := filter_not_length (highTerms b p) (fun t => value t.1 i)
    simp only [highCount,highIncidence,restrictedRows,List.map_cons,List.sum_cons] at ih ⊢
    unfold highAvoid at h
    omega

theorem high_count_le_size (b : Nat) (rows : List Poly) :
    highCount b rows≤sparseSize rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have le := List.length_filter_le (fun t : Term => decide (b≤weight t.1)) p
    simp only [highCount,sparseSize,List.map_cons,List.sum_cons] at ih ⊢
    unfold highTerms at ih ⊢
    omega

theorem no_high_cap {n b : Nat} {rows : List Poly}
    (fit : ∀ p∈rows,Fits n p) (zero : highCount (b+1) rows=0) :
    ∀ p∈rows,degreeOK n b p=true := by
  induction rows with
  | nil => simp
  | cons p ps ih =>
    simp only [highCount,List.map_cons,List.sum_cons] at zero
    have head : (highTerms (b+1) p).length=0 := by omega
    have tail : highCount (b+1) ps=0 := by simpa [highCount] using (show (ps.map fun p => (highTerms (b+1) p).length).sum=0 by omega)
    intro q hq
    rcases List.mem_cons.mp hq with rfl|mem
    · apply degreeOK_iff.mpr
      refine ⟨fit q (by simp),?_⟩
      intro t ht
      apply Nat.le_of_not_gt
      intro high
      have tm : t∈highTerms (b+1) q := List.mem_filter.mpr ⟨ht,decide_eq_true (by omega)⟩
      have pos := List.length_pos_of_mem tm
      omega
    · exact ih (fun r hr => fit r (by simp [hr])) tail q mem

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
