import PvsNP.BooleanClosureBarrier

/-! Support masks of finite index sets. Equality is extensional in
membership; the number of true positions equals the number of
distinct in-range indices. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable (union)

def indexMask (n : Nat) (is : List Nat) : Bits :=
  Affine.read n is.contains

theorem index_mask_length (n : Nat) (is : List Nat) : (indexMask n is).length=n :=
  Affine.read_length _ _

theorem index_mask_value {n : Nat} {is : List Nat} {i : Nat} (h : i<n) :
    value (indexMask n is) i=is.contains i :=
  Affine.read_value _ _ h

theorem index_mask_congr {n : Nat} {is js : List Nat} (h : ∀ i,i<n → (i∈is ↔ i∈js)) :
    indexMask n is=indexMask n js := by
  apply value_ext (by simp [index_mask_length])
  intro i
  by_cases lt : i<n
  · rw [index_mask_value lt,index_mask_value lt]
    exact Bool.eq_iff_iff.mpr ((List.contains_iff_mem).trans ((h i lt).trans List.contains_iff_mem.symm))
  · have il : (indexMask n is).length≤i := by rw [index_mask_length]; omega
    have jl : (indexMask n js).length≤i := by rw [index_mask_length]; omega
    simp [value,List.getElem?_eq_none il,List.getElem?_eq_none jl]

theorem index_mask_mem_eq {n : Nat} {is js : List Nat} (eq : indexMask n is=indexMask n js)
    {i : Nat} (lt : i<n) : i∈is ↔ i∈js := by
  have e := congrArg (fun w : Bits => value w i) eq
  rw [index_mask_value lt,index_mask_value lt] at e
  rw [←List.contains_iff_mem,←List.contains_iff_mem,e]

theorem index_mask_weight_le (n : Nat) (is : List Nat) : weight (indexMask n is)≤is.length := by
  change weight ((List.range n).map is.contains)≤is.length
  rw [weight_map]
  apply List.Nodup.length_le_of_subset ((List.nodup_range).filter _)
  intro i hi
  exact List.contains_iff_mem.mp (List.mem_filter.mp hi).2

theorem index_mask_weight {n : Nat} {is : List Nat} (nd : is.Nodup) (bd : ∀ i∈is,i<n) :
    weight (indexMask n is)=is.length := by
  apply Nat.le_antisymm (index_mask_weight_le _ _)
  change is.length≤weight ((List.range n).map is.contains)
  rw [weight_map]
  apply nd.length_le_of_subset
  intro i hi
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (bd i hi),List.contains_iff_mem.mpr hi⟩

theorem variable_mask_value (n i j : Nat) (lt : j<n) :
    value (variableMask n i) j=(i==j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact value_zero n j
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        have jl : j<n := by omega
        exact (ih i j jl).trans (by simp)

theorem singleton_mask (n i : Nat) : indexMask n [i]=variableMask n i := by
  apply value_ext (by rw [index_mask_length,variable_mask_length])
  intro j
  by_cases lt : j<n
  · rw [index_mask_value lt,variable_mask_value n i j lt]
    simp [BEq.beq,eq_comm]
  · have a : (indexMask n [i]).length≤j := by rw [index_mask_length]; omega
    have b : (variableMask n i).length≤j := by rw [variable_mask_length]; omega
    simp [value,List.getElem?_eq_none a,List.getElem?_eq_none b]

theorem empty_mask (n : Nat) : indexMask n []=List.replicate n false := by
  apply value_ext (by simp [index_mask_length])
  intro i
  rw [value_zero]
  by_cases lt : i<n
  · rw [index_mask_value lt]
    rfl
  · have le : (indexMask n []).length≤i := by rw [index_mask_length]; omega
    simp [value,List.getElem?_eq_none le]

theorem union_value (a b : Bits) (h : a.length=b.length) (i : Nat) :
    value (union a b) i=(value a i || value b i) := by
  induction a generalizing b i with
  | nil => have e : b=[] := List.length_eq_zero_iff.mp h.symm; subst b; rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys (by simpa using h) i

theorem index_union (n : Nat) (is js : List Nat) :
    union (indexMask n is) (indexMask n js)=indexMask n (is++js) := by
  apply value_ext (by simp [union,index_mask_length])
  intro i
  rw [union_value _ _ (by simp [index_mask_length])]
  by_cases lt : i<n
  · simp [index_mask_value lt]
  · have out (s : List Nat) : value (indexMask n s) i=false := by
      have le : (indexMask n s).length≤i := by rw [index_mask_length]; omega
      simp [value,List.getElem?_eq_none le]
    simp [out]

theorem pair_mask_weight {n i j : Nat} (hi : i<n) (hj : j<n) (ne : i≠j) :
    weight (indexMask n [i,j])=2 := by
  apply index_mask_weight (by simp [ne])
  intro k hk
  simp at hk
  rcases hk with rfl|rfl <;> assumption

theorem triple_mask_weight {n i j k : Nat} (hi : i<n) (hj : j<n) (hk : k<n)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    weight (indexMask n [i,j,k])=3 := by
  apply index_mask_weight (by simp [ij,ik,jk])
  intro a ha
  simp at ha
  rcases ha with rfl|rfl|rfl <;> assumption

theorem triple_incident {n i j k : Nat} (h : i=k ∨ j=k) :
    indexMask n [i,j,k]=indexMask n [i,j] := by
  apply index_mask_congr
  intro a _
  rcases h with rfl|rfl <;> simp [or_comm]

theorem triple_cancel {n i j i' j' k : Nat}
    (ik : i≠k) (jk : j≠k) (ik' : i'≠k) (jk' : j'≠k)
    (e : indexMask n [i,j,k]=indexMask n [i',j',k]) :
    indexMask n [i,j]=indexMask n [i',j'] := by
  apply index_mask_congr
  intro t lt
  have q := index_mask_mem_eq e lt
  by_cases tk : t=k
  · subst t
    simp [Ne.symm ik,Ne.symm jk,Ne.symm ik',Ne.symm jk']
  · simpa [tk] using q

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
