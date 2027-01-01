import PvsNP.BooleanPCGlobalNormal

/-! The global reduction kills each bounded input clause
polynomial and fixes the constant one. The input scope guard
is the same as for the checked polynomial-calculus system. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Triangular (Vector zero add Below)
open ParityProjection (value words words_nodup)

theorem coord_zero_eval {n : Nat} {p : Poly} (pf : Fits n p)
    (z : coord n p=zero) : ∀ a : Bits,a.length=n → odd (eval a p)=false := by
  have empty : reduce p=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    have tf := fits_reduce pf t ht
    have e := congrFun z (monomialRank n t.1)
    rw [←coord_equiv (fits_reduce pf) pf (reduce_equiv n p),coord_rank tf,
      coefficient_unique (reduce_unique p) ht,reduce_one ht,odd_one] at e
    contradiction
  intro a _
  rw [←odd_reduce a p,empty]
  rfl

theorem coord_eq_eval {n : Nat} {p q : Poly} (pf : Fits n p) (qf : Fits n q)
    (e : coord n p=coord n q) : Equivalent n p q := by
  have z : coord n (p++q)=zero := by rw [coord_append,e,Triangular.add_self]
  intro a al
  have v := coord_zero_eval (fits_append' pf qf) z a al
  rw [eval_append,odd_add] at v
  cases hp : odd (eval a p) <;> cases hq : odd (eval a q) <;> simp [hp,hq] at v ⊢

theorem ideal_space_mem_iff {n : Nat} {f : Formula} {p : Poly} (pf : Fits n p) :
    (idealSpace n f).mem (coord n p) ↔ Vanishes n f p := by
  constructor
  · rintro ⟨q,qf,qv,eq⟩ a al sat
    rw [←coord_eq_eval qf pf eq a al]
    exact qv a al sat
  · intro h
    exact ⟨p,pf,h,rfl⟩

theorem empty_space {n : Nat} {v : Vector} (h : (idealSpace n []).mem v) : v=zero := by
  obtain ⟨p,pf,pv,rfl⟩ := h
  funext i
  classical
  by_cases ex : ∃ s : Bits,s.length=n ∧ monomialRank n s=i
  · obtain ⟨s,sl,rfl⟩ := ex
    rw [coord_rank sl,odd_zero_coefficients pf (fun a al => pv a al rfl) s sl]
    rfl
  · exact coord_gap ex p

theorem empty_normal {n k : Nat} (v : Vector) (h : Below k v) :
    Triangular.normal (idealSpace n []) k v=v := by
  apply Triangular.normal_unique h h
  · intro i piv
    obtain ⟨p,pm,eq,_⟩ := piv
    rw [empty_space pm] at eq
    contradiction
  · rw [Triangular.add_self]
    exact (idealSpace n []).zero_mem

theorem zero_mask_variables (n : Nat) : maskVariables (List.replicate n false)=[] := by
  apply List.length_eq_zero_iff.mp
  rw [mask_variables_length,weight_zero]

theorem global_one {n r a b D : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) :
    globalReduce plan (constant n 1)=coord n (constant n 1) := by
  let s := List.replicate n false
  have sl : s.length=n := by simp [s]
  have sw : weight s=0 := weight_zero n
  have support := plan.valid s sl (by omega)
  have e : plan.atMask s=[] := support_empty ex apos (by simpa [s,zero_mask_variables] using support)
  have pb := coord_degree (show degreeOK n D (constant n 1)=true from degreeOK_iff.mpr
    ⟨fits_constant _ _,fun t ht => by
      have eq : t=(s,1) := by simpa [constant,s] using ht
      simp [eq,sw]⟩)
  change extendRows (globalRow plan) (words n) [(s,1)]=_
  rw [extendRows_single _ (words_nodup n) (cube_member sl),odd_one]
  change Triangular.normal (idealSpace n (selectedFormula f (plan.atMask s))) _ _=_
  rw [e]
  exact empty_normal _ pb

theorem global_one_nonzero {n r a b D : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) :
    globalReduce plan (constant n 1)≠zero := by
  rw [global_one plan ex apos]
  intro eq
  have c := congrFun eq (monomialRank n (List.replicate n false))
  rw [coord_rank (by simp),constant,coefficient] at c
  simp [coefficient,odd_one,Triangular.zero] at c

theorem supports_subset {c : Clause} {is : List Nat} (h : is∈supports c) :
    is⊆c.map Literal.index := by
  induction c generalizing is with
  | nil => simp [supports] at h; simp [h]
  | cons l cs ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨js,hj,rfl⟩ := List.mem_map.mp h
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · simp
      · simp [ih hj hi]
    · cases b : l.positive
      · simp [b] at h
      · have hi : is∈supports cs := by simpa [b] using h
        intro i hm
        simp [ih hi hm]

theorem mask_subset_of_indices {n : Nat} {is js : List Nat} (inc : is⊆js) :
    maskVariables (indexMask n is)⊆maskVariables (indexMask n js) := by
  intro i hi
  obtain ⟨il,bit⟩ := mask_variables_mem.mp hi
  have lt : i<n := by simpa [index_mask_length] using il
  rw [index_mask_value lt] at bit
  exact mask_variables_mem.mpr ⟨by simpa [index_mask_length] using lt,
    by rw [index_mask_value lt]; exact List.contains_iff_mem.mpr (inc (List.contains_iff_mem.mp bit))⟩

theorem global_axiom {n r a b D : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (bd : BooleanPolynomial.Bounded n f) (ex : BoundaryExpansion n f r a b)
    (apos : 0<a) (budget : 2*b*D≤a*r) (rpos : 0<r)
    {j : Nat} (hj : j<f.length) (width : (InterfaceTable.clauseScope (clauseAt f j)).length≤D) :
    globalReduce plan (clauseFalse n (clauseAt f j))=zero := by
  let c := clauseAt f j
  let s := hyperKey n c
  let A := plan.atMask s
  have sl : s.length=n := index_mask_length _ _
  have same : s=indexMask n (InterfaceTable.clauseScope c) := by
    apply index_mask_congr
    intro i _
    simp [InterfaceTable.clauseScope]
  have sd : weight s≤D := by
    rw [same]
    exact Nat.le_trans (index_mask_weight_le _ _) width
  have sup := plan.valid s sl sd
  have js : j∈A := support_axiom bd hj rpos sup
  have cb := bd c (clause_at_mem hj)
  let p := supportPoly n c
  have pc : degreeOK n D p=true := degreeOK_iff.mpr ⟨support_fit _ _,?_⟩
  · rw [←global_equiv plan (support_fit n c) (fits_clause_false n c) (support_equiv cb),
      global_agreement plan bd ex apos budget sup.1.1 pc]
    · apply (Triangular.normal_kernel (coord_degree pc)).mpr
      apply (ideal_space_mem_iff (support_fit n c)).mpr
      intro w wl sat
      rw [support_equiv cb w wl]
      have ev := eval_clause_false w c (fun l hl => by rw [wl]; exact cb l hl)
      rw [wl] at ev
      rw [ev]
      have cs : clauseSat w c=true := List.all_eq_true.mp sat c (List.mem_map.mpr ⟨j,js,rfl⟩)
      rw [cs]
      rfl
    · intro t ht
      obtain ⟨is,hi,rfl⟩ := List.mem_map.mp ht
      have td : weight (indexMask n is)≤D := (degreeOK_iff.mp pc).2 _ ht
      exact support_monotone (plan.valid _ (index_mask_length _ _) td) sup
        (mask_subset_of_indices (supports_subset hi))
  · intro t ht
    obtain ⟨is,hi,rfl⟩ := List.mem_map.mp ht
    have sub := mask_subset_of_indices (n := n) (supports_subset hi)
    have le : (maskVariables (indexMask n is)).length≤(maskVariables s).length := List.Nodup.length_le_of_subset ((List.nodup_range).filter _) sub
    rw [mask_variables_length,mask_variables_length] at le
    exact Nat.le_trans le sd

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
