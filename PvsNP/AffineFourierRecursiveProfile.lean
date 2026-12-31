import PvsNP.AffineFourierRecursiveEnum

/-! Branching decisions and quotient dimensions depend only on
coefficient masks, not on literal offsets or signs. Calculate
the exact uncompressed query profile using one representative
per node instead of enumerating the interface cube to measure it. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def clauseMasks (c : List FormLiteral) : List Bits := c.map fun l => l.1.1

inductive SameMasks : ClauseTree → ClauseTree → Prop
  | empty : SameMasks .empty .empty
  | leaf {c d : List FormLiteral} (e : clauseMasks c=clauseMasks d) : SameMasks (.leaf c) (.leaf d)
  | node {l r l' r' : ClauseTree} (a : SameMasks l l') (b : SameMasks r r') :
      SameMasks (.node l r) (.node l' r')

theorem same_masks_refl (t : ClauseTree) : SameMasks t t := by
  induction t with
  | empty => exact .empty
  | leaf c => exact .leaf rfl
  | node l r il ir => exact .node il ir

theorem same_masks_homogeneous {t u : ClauseTree} (h : SameMasks t u) :
    homogeneous t.flatten=homogeneous u.flatten := by
  induction h with
  | empty => rfl
  | leaf e =>
    change _=[] ++ _
    -- A leaf contributes exactly its list of coefficient masks.
    simp only [ClauseTree.flatten,homogeneous,List.flatMap_cons,List.flatMap_nil,List.append_nil, List.nil_append]
    have q := congrArg (List.map fun s : Bits => (s,false)) e
    simpa [clauseMasks,List.map_map,Function.comp_def] using q
  | node _ _ il ir => simp [ClauseTree.flatten,homogeneous_append,il,ir]

theorem fiber_clause_masks (p : Plan) (w : Bits) (c : List FormLiteral) :
    clauseMasks (c.map (fun l => pullLiteral (fiberDirection p) (shiftLiteral (representative p w) l)))=
      (clauseMasks c).map (fun s => (rowForm (fiberDirection p) (s,false)).1) := by
  simp only [clauseMasks,List.map_map,Function.comp_def]
  rfl

theorem same_masks_fiber (p : Plan) (w v : Bits) {t u : ClauseTree} (h : SameMasks t u) :
    SameMasks (fiberTree p w t) (fiberTree p v u) := by
  induction h with
  | empty => exact .empty
  | leaf e =>
    apply SameMasks.leaf
    rw [fiber_clause_masks,fiber_clause_masks,e]
  | node a b il ir => exact .node il ir

theorem fiber_plan_masks (n : Nat) {l r u v : ClauseTree}
    (hl : SameMasks l u) (hr : SameMasks r v) :
    fiberPlan n l.flatten r.flatten=fiberPlan n u.flatten v.flatten := by
  have e := same_masks_homogeneous hl
  have d := same_masks_homogeneous hr
  simp [fiberPlan,cutBoundary,prefixKernel,prefixRows,suffixKernel,e,d]

theorem enum_leaf_masks (n : Nat) {t u : ClauseTree} (h : SameMasks t u) :
    (enumLeaf n t.flatten).queries=(enumLeaf n u.flatten).queries := by
  rw [enum_leaf_queries,enum_leaf_queries]
  simp [enumQuotientQueries,same_masks_homogeneous h]

def recursiveProfile : Nat → Nat → ClauseTree → Nat
  | 0,n,t => enumQuotientQueries n t.flatten
  | _+1,n,.empty => enumQuotientQueries n []
  | _+1,n,.leaf c => enumQuotientQueries n [c]
  | fuel+1,n,.node l r =>
    match fiberPlan n l.flatten r.flatten with
    | none => enumQuotientQueries n (l.flatten++r.flatten)
    | some p =>
      let w := List.replicate (pivotCount p) false
      2^pivotCount p*(recursiveProfile fuel p.freeCount (fiberTree p w l)+
        recursiveProfile fuel p.freeCount (fiberTree p w r))

theorem recursive_profile_masks (fuel n : Nat) {t u : ClauseTree} (h : SameMasks t u) :
    recursiveProfile fuel n t=recursiveProfile fuel n u := by
  induction fuel generalizing n t u with
  | zero => simp [recursiveProfile,enumQuotientQueries,same_masks_homogeneous h]
  | succ fuel ih =>
    cases h with
    | empty => rfl
    | leaf e =>
      have h := same_masks_homogeneous (SameMasks.leaf e)
      simp only [ClauseTree.flatten] at h
      simp [recursiveProfile,enumQuotientQueries,h]
    | node hl hr =>
      simp only [recursiveProfile]
      rw [fiber_plan_masks n hl hr]
      split
      · simp [enumQuotientQueries,homogeneous_append,same_masks_homogeneous hl,same_masks_homogeneous hr]
      · rename_i p _
        rw [ih _ (same_masks_fiber p _ _ hl),ih _ (same_masks_fiber p _ _ hr)]

theorem recursive_profile_exact (fuel n : Nat) (t : ClauseTree) :
    (recursiveEnum fuel n t).queries=recursiveProfile fuel n t := by
  induction fuel generalizing n t with
  | zero => exact enum_leaf_queries n t.flatten
  | succ fuel ih =>
    cases t with
    | empty => exact enum_leaf_queries n []
    | leaf c => exact enum_leaf_queries n [c]
    | node l r =>
      simp only [recursiveEnum,recursiveProfile]
      cases ep : fiberPlan n l.flatten r.flatten with
      | none => exact enum_leaf_queries n (l.flatten++r.flatten)
      | some p =>
        rw [aggregate_enum_queries]
        let w0 := List.replicate (pivotCount p) false
        let k := recursiveProfile fuel p.freeCount (fiberTree p w0 l)+
          recursiveProfile fuel p.freeCount (fiberTree p w0 r)
        have e : (words (pivotCount p)).map (fun w =>
            (EnumMeasured.product p.freeCount
              (recursiveEnum fuel p.freeCount (fiberTree p w l))
              (recursiveEnum fuel p.freeCount (fiberTree p w r))).queries)=
            (words (pivotCount p)).map (fun _ => k) := by
          apply List.map_congr_left
          intro w _
          change (recursiveEnum fuel p.freeCount (fiberTree p w l)).queries+
            (recursiveEnum fuel p.freeCount (fiberTree p w r)).queries=k
          rw [ih,ih,recursive_profile_masks fuel _ (same_masks_fiber p w w0 (same_masks_refl l)),
            recursive_profile_masks fuel _ (same_masks_fiber p w w0 (same_masks_refl r))]
        rw [e,sum_map_const,ParityProjection.words_length]

end PvsNP.CNF.Affine.Fourier
