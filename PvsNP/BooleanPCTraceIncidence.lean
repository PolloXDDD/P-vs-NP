import PvsNP.BooleanPCTraceSize

/-! Averaging over variable incidences finds an actual variable
present in a large fraction of the high-degree monomial occurrences.
The set of variables used by high monomials shrinks under either
restriction, providing a well-founded measure even on the one branch. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open FiniteSampling

def highPool (b : Nat) (rows : List Poly) : Poly := rows.flatMap (highTerms b)

theorem high_pool_length (b : Nat) (rows : List Poly) :
    (highPool b rows).length=highCount b rows := by
  simp [highPool,highCount,List.length_flatMap]

theorem incidence_pool (b i : Nat) (rows : List Poly) :
    highIncidence b i rows=((highPool b rows).filter fun t => value t.1 i).length := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    simp [highPool,highIncidence,List.filter_append] at ih ⊢
    omega

theorem high_pool_fit {n d b : Nat} {inputs rows : List Poly}
    (h : Chronological n d inputs rows) : Fits n (highPool b rows) := by
  intro t ht
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp ht
  exact degreeOK_fits (h.cap p hp) t (List.mem_filter.mp hm).1

theorem high_incidence_sum {n b : Nat} {rows : List Poly}
    (fit : Fits n (highPool b rows)) :
    b*highCount b rows≤((List.range n).map fun i => highIncidence b i rows).sum := by
  have eq : ((List.range n).map fun i => highIncidence b i rows).sum=
      ((highPool b rows).map fun t => weight t.1).sum := by
    simp only [incidence_pool,←sum_indicator]
    rw [sum_swap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [sum_indicator,←fit t ht]
    exact mask_variables_length t.1
  rw [eq,←high_pool_length]
  have le := sum_le_sum (highPool b rows) (fun _ => b) (fun t => weight t.1) (by
    intro t ht
    obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp ht
    exact of_decide_eq_true (List.mem_filter.mp hm).2)
  rw [sum_const] at le
  simpa [Nat.mul_comm] using le

theorem high_incidence_choice {n b : Nat} {rows : List Poly}
    (fit : Fits n (highPool b rows)) (pos : 0<b*highCount b rows) :
    ∃ i,i<n ∧ b*highCount b rows≤n*highIncidence b i rows := by
  have h := high_incidence_sum fit
  apply Classical.byContradiction
  intro absent
  have npos : 0<n := by
    by_cases nz : n=0
    · subst n; simp at h; omega
    · omega
  have strict : ∀ i∈List.range n,n*highIncidence b i rows<b*highCount b rows := by
    intro i hm
    apply Nat.lt_of_not_ge
    exact fun le => absent ⟨i,List.mem_range.mp hm,le⟩
  have scaled : ((List.range n).map fun i => n*highIncidence b i rows).sum≤
      ((List.range n).map fun _ => b*highCount b rows-1).sum :=
    sum_le_sum _ _ _ (fun i hm => by have s := strict i hm; omega)
  have pull (xs : List Nat) : (xs.map fun i => n*highIncidence b i rows).sum=
      n*(xs.map fun i => highIncidence b i rows).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.mul_add]
  rw [pull,sum_const,List.length_range] at scaled
  have big := Nat.mul_le_mul_left n h
  have lt : n*(b*highCount b rows-1)<n*(b*highCount b rows) :=
    Nat.mul_lt_mul_of_pos_left (by omega) npos
  omega

def highVariables (n b : Nat) (rows : List Poly) : List Nat :=
  (List.range n).filter fun i => 0<highIncidence b i rows

theorem high_variables_mem {n b i : Nat} {rows : List Poly} :
    i∈highVariables n b rows ↔ i<n ∧ 0<highIncidence b i rows := by
  simp [highVariables]

theorem high_incidence_pos_iff {b i : Nat} {rows : List Poly} :
    0<highIncidence b i rows ↔ ∃ t∈highPool b rows,value t.1 i=true := by
  rw [incidence_pool]
  constructor
  · intro h
    have ne : ((highPool b rows).filter fun t => value t.1 i)≠[] := by intro e; simp [e] at h
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨t,(List.mem_filter.mp ht).1,(List.mem_filter.mp ht).2⟩
  · rintro ⟨t,ht,v⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ht,v⟩)

theorem high_pool_restrict_origin {b i : Nat} {v : Bool} {rows : List Poly} {t : Term}
    (ht : t∈highPool b (restrictedRows i v rows)) :
    ∃ u∈highPool b rows,t.1=u.1.set i false := by
  obtain ⟨p,hp,tm⟩ := List.mem_flatMap.mp ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨mem,deg⟩ := List.mem_filter.mp tm
  obtain ⟨z,hz,e⟩ := reduce_support_origin mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  have w := clear_weight u.1 i
  change t.1=u.1.set i false at e
  have d : b≤weight t.1 := of_decide_eq_true deg
  rw [e] at d
  exact ⟨u,List.mem_flatMap.mpr ⟨q,hq,List.mem_filter.mpr
    ⟨(List.mem_filter.mp hu).1,decide_eq_true (by omega)⟩⟩,e⟩

theorem high_variables_restrict {n b i : Nat} {v : Bool} {rows : List Poly}
    (active : i∈highVariables n b rows) :
    (highVariables n b (restrictedRows i v rows)).length<(highVariables n b rows).length := by
  let old := highVariables n b rows
  let new := highVariables n b (restrictedRows i v rows)
  have nd : new.Nodup := List.Pairwise.filter _ List.nodup_range
  have sub : new⊆old.filter (· != i) := by
    intro j hj
    obtain ⟨jl,positive⟩ := high_variables_mem.mp hj
    obtain ⟨t,ht,bit⟩ := high_incidence_pos_iff.mp positive
    obtain ⟨u,hu,e⟩ := high_pool_restrict_origin ht
    have ne : j≠i := by
      intro eq
      subst j
      rw [e,cleared_value] at bit
      contradiction
    have oldbit : value u.1 j=true := by
      rw [e,set_other (Ne.symm ne)] at bit
      exact bit
    exact List.mem_filter.mpr ⟨high_variables_mem.mpr ⟨jl,high_incidence_pos_iff.mpr ⟨u,hu,oldbit⟩⟩,by simp [ne]⟩
  have le := nd.length_le_of_subset sub
  have eq := filter_not_length old (fun j => j==i)
  have pos : 0<(old.filter (fun j => j==i)).length := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨active,by simp⟩)
  have same : old.filter (fun j => !(j==i))=old.filter (· != i) := rfl
  rw [same] at eq
  change new.length<old.length
  omega

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
