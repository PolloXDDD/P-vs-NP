import PvsNP.BooleanDegreeComplete
import PvsNP.BooleanRefutationCost

/-! The fixed-degree construction guards distinct clause scope
before expansion. Every normalized intermediate of an admitted
clause has supports contained in that scope, so even repeated
literals cannot force an exponential-in-n intermediate at fixed d. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Degree
open DecisionDiagram.Branching.CoverTable (union)

theorem contained_weight {s a : Bits} (h : contained s a=true) : weight s≤weight a := by
  induction s generalizing a with
  | nil => simp [weight]
  | cons b bs ih =>
    cases a with
    | nil => simp [contained] at h
    | cons x xs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      change (!b || x)=true at head
      have htail := ih tail
      cases b <;> cases x
      · simpa [weight] using htail
      · simp [weight]; omega
      · simp at head
      · simp [weight]; omega

theorem weight_map {α : Type} (xs : List α) (f : α → Bool) :
    weight (xs.map f)=(xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : f x <;> simp [weight,e,ih,Nat.add_comm]

theorem scope_mask_eval (n : Nat) (c : Clause) (l : Literal)
    (hl : l∈c) (lt : l.index<n) :
    contained (variableMask n l.index)
      (Affine.read n (InterfaceTable.clauseScope c).contains)=true := by
  let a := Affine.read n (InterfaceTable.clauseScope c).contains
  have len : a.length=n := Affine.read_length _ _
  have h : l.index<a.length := by omega
  have e := variable_mask_eval a l.index h
  have va := Affine.read_value n (InterfaceTable.clauseScope c).contains lt
  change ParityProjection.value a l.index=_ at va
  rw [ParityProjection.value,List.getElem?_eq_getElem h] at va
  change contained (variableMask n l.index) a=true
  rw [show variableMask n l.index=variableMask a.length l.index by rw [len],e]
  exact va.trans (List.contains_iff_mem.mpr (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩)))

theorem literal_support {n : Nat} {l : Literal} {a : Bits}
    (al : a.length=n) (h : contained (variableMask n l.index) a=true) :
    ∀ t∈literalFalse n l,contained t.1 a=true := by
  intro t ht
  unfold literalFalse at ht
  split at ht
  · rcases List.mem_append.mp ht with ht|ht
    · have eq : t=(List.replicate n false,1) := by simpa [constant] using ht
      rw [eq,←al]
      exact contained_zero a
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      have eq : u=(variableMask n l.index,1) := by simpa [varPoly] using hu
      simpa [eq] using h
  · have eq : t=(variableMask n l.index,1) := by simpa [varPoly] using ht
    simpa [eq] using h

theorem clause_support {n : Nat} {c : Clause} {a : Bits}
    (al : a.length=n) (h : ∀ l∈c,contained (variableMask n l.index) a=true) :
    ∀ t∈clauseFalse n c,contained t.1 a=true := by
  induction c with
  | nil =>
    intro t ht
    have eq : t=(List.replicate n false,1) := by simpa [clauseFalse,constant] using ht
    rw [eq,←al]
    exact contained_zero a
  | cons l ls ih =>
    intro t ht
    obtain ⟨u,hu,eq⟩ := merge_key (List.mem_filter.mp ht).1
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    rw [eq,mulTerm,contained_union (al.symm ▸ fits_literal n l p hp)
      (al.symm ▸ fits_clause_false n ls q hq),
      literal_support al (h l (by simp)) p hp,
      ih (fun j hj => h j (by simp [hj])) q hq]
    rfl

theorem admitted_support {n d : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<n) (cap : (InterfaceTable.clauseScope c).length≤d) :
    ∀ t∈clauseFalse n c,t.1∈basis n d := by
  let s := InterfaceTable.clauseScope c
  let a := Affine.read n s.contains
  have al : a.length=n := Affine.read_length _ _
  have count : weight a≤s.length := by
    change weight ((List.range n).map s.contains)≤s.length
    rw [weight_map]
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro i hi
    exact List.contains_iff_mem.mp (List.mem_filter.mp hi).2
  intro t ht
  have contained := clause_support al (fun l hl => scope_mask_eval n c l hl (bd l hl)) t ht
  exact (mem_basis n d t.1).mpr ⟨fits_clause_false n c t ht,by
    have h := contained_weight contained
    change s.length≤d at cap
    omega⟩

theorem clause_unique (n : Nat) (c : Clause) : Unique (clauseFalse n c) := by
  cases c
  · simp [clauseFalse,constant,Unique]
  · exact normalize_unique _

theorem admitted_count {n d : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<n) (cap : (InterfaceTable.clauseScope c).length≤d) :
    (clauseFalse n c).length≤(n+1)^d := by
  have nd : ((clauseFalse n c).map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact clause_unique n c
  have inc : (clauseFalse n c).map Prod.fst⊆basis n d := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    exact admitted_support bd cap t ht
  have h := Nat.le_trans (nd.length_le_of_subset inc) (basis_count n d)
  simpa using h

theorem multiple_count {n d : Nat} {c : Clause} (s : Bits)
    (bd : ∀ l∈c,l.index<n) (cap : (InterfaceTable.clauseScope c).length≤d) :
    (multiple n c s).length≤(n+1)^d := by
  apply Nat.le_trans (Refutation.normalize_length _)
  simpa [multiple,mul] using admitted_count bd cap

theorem suffix_admitted {c tail : Clause} {n d : Nat} (sub : tail⊆c)
    (bd : ∀ l∈c,l.index<n) (cap : (InterfaceTable.clauseScope c).length≤d) :
    (clauseFalse n tail).length≤(n+1)^d := by
  have nd := PvsNP.CutRank.nodup_unique (tail.map Literal.index)
  have inc : InterfaceTable.clauseScope tail⊆InterfaceTable.clauseScope c := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l,sub hl,rfl⟩)
  have bound := nd.length_le_of_subset inc
  exact admitted_count (fun l hl => bd l (sub hl))
    (Nat.le_trans bound cap)

end PvsNP.CNF.BooleanPolynomial.Degree
