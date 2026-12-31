import PvsNP.AffineFourierFiberDecision

/-! Each side loses precisely the interface dimension when
conditioned. Counting by explicit local quotient cubes consequently
uses exactly the indicated number of candidate predicate evaluations;
this is a parameterized charge, not a general polynomial bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

theorem pull_observable_budget {n : Nat} {h s : Space} {f : FormCNF}
    (hf : FormBounded n f) (hh : h.Valid n) (zh : Model h.basis (List.replicate n false))
    (hs : s.Valid n) (eq : suffixKernel n f=some s) (es : Equiv n s.basis (homogeneous f))
    (inc : Included n s h) :
    observableRank h.key.free (pullFormula h f)+n=observableRank n f+h.key.free := by
  have q := pull_kernel_nullity hh zh hs es inc
  have r := observable_rank_identity hf
  have t := observable_rank_identity (pull_formula_bounded hh f)
  rw [eq,nullity] at r
  rw [q] at t
  omega

theorem conditional_rank_dimensions {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p) (w : Bits) :
    observableRank p.freeCount (fiberFormula p w f)+pivotCount p=observableRank n f ∧
    observableRank p.freeCount (fiberFormula p w g)+pivotCount p=observableRank n g := by
  obtain ⟨hh,width,_,_⟩ := fiber_plan_info hf hg ep
  obtain ⟨s,es,hs,eqs⟩ := suffix_exists hf
  obtain ⟨t,et,ht,eqt⟩ := suffix_exists hg
  obtain ⟨b,eb,hb,eqb⟩ := boundary_exists hs ht
  have same : prefixKernel n [] f=suffixKernel n f := rfl
  have e : buildPlan n (dualRows b)=some p := by
    simpa [fiberPlan,cutBoundary,same,es,et,eb] using ep
  have eh : dualSpace n b=some (fiberDirection p) := by simp [dualSpace,normalizeSpace,e,fiberDirection]
  have eqh := (normalize_space_valid (dual_rows_bounded hb) eh).2.1
  have zh := (eqh _ (by simp)).mpr (dual_zero n b)
  obtain ⟨sf,sg⟩ := common_kernel_included hs ht hb eqb eqh
  have a := pull_observable_budget hf hh zh hs es eqs sf
  have c := pull_observable_budget hg hh zh ht et eqt sg
  change observableRank p.freeCount (pullFormula (fiberDirection p) f)+n=observableRank n f+p.freeCount at a
  change observableRank p.freeCount (pullFormula (fiberDirection p) g)+n=observableRank n g+p.freeCount at c
  have ea : observableRank p.freeCount (fiberFormula p w f)=
      observableRank p.freeCount (pullFormula (fiberDirection p) f) := by
    unfold observableRank fiberFormula
    rw [pull_shift_homogeneous]
  have ec : observableRank p.freeCount (fiberFormula p w g)=
      observableRank p.freeCount (pullFormula (fiberDirection p) g) := by
    unfold observableRank fiberFormula
    rw [pull_shift_homogeneous]
  have len := pivot_free_width p
  omega

/-- Explicit enumeration in the observable quotient, never the
invisible directions. -/
def enumQuotientCount (n : Nat) (f : FormCNF) : Nat :=
  match buildPlan n (homogeneous f) with
  | none => 0
  | some p => 2^p.freeCount*((words (pivotCount p)).filter (testForms (quotientFormula p f))).length

theorem enum_quotient_exact {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    enumQuotientCount n f=countForms n [] f := by
  obtain ⟨p,ep⟩ := quotient_plan_exists hf
  rw [enumQuotientCount,ep,quotient_count hf ep,
    count_forms_exact (by intro r hr; contradiction) (quotient_bound p f)]
  simp [accepted,systemTest]

def enumQuotientQueries (n : Nat) (f : FormCNF) : Nat :=
  match buildPlan n (homogeneous f) with
  | none => 0
  | some p => (words (pivotCount p)).length

theorem enum_quotient_queries {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    enumQuotientQueries n f=2^observableRank n f := by
  obtain ⟨p,ep⟩ := quotient_plan_exists hf
  simp [enumQuotientQueries,observableRank,ep,ParityProjection.words_length]

def enumFiberCount (p : Plan) (w : Bits) (f g : FormCNF) : Nat :=
  (enumQuotientCount p.freeCount (fiberFormula p w f)*
    enumQuotientCount p.freeCount (fiberFormula p w g))/2^p.freeCount

theorem enum_fiber_count_exact {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p)
    (w : Bits) :
    enumFiberCount p w f g=countForms p.freeCount [] (fiberFormula p w (f++g)) := by
  obtain ⟨hh,_,_,_⟩ := fiber_plan_info hf hg ep
  rw [enumFiberCount,enum_quotient_exact (fiber_formula_bounded hh w f),
    enum_quotient_exact (fiber_formula_bounded hh w g),←fiber_count_product hf hg ep w,
    Nat.mul_comm,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

def enumFiberQueries (p : Plan) (w : Bits) (f g : FormCNF) : Nat :=
  enumQuotientQueries p.freeCount (fiberFormula p w f)+
    enumQuotientQueries p.freeCount (fiberFormula p w g)

def enumConditionalCount (n : Nat) (f g : FormCNF) : Nat :=
  match fiberPlan n f g with
  | none => enumQuotientCount n (f++g)
  | some p => ((words (pivotCount p)).map fun w => enumFiberCount p w f g).sum

theorem enum_conditional_exact {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) :
    enumConditionalCount n f g=countForms n [] (f++g) := by
  obtain ⟨p,ep⟩ := fiber_plan_exists hf hg
  obtain ⟨hh,width,_,_⟩ := fiber_plan_info hf hg ep
  rw [enumConditionalCount,ep,←fiber_sum_count hh width (bounded_cat hf hg)]
  unfold fiberCountList
  change ((words (pivotCount p)).map (fun w => enumFiberCount p w f g)).sum=_
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  exact enum_fiber_count_exact hf hg ep w

def enumConditionalQueries (n : Nat) (f g : FormCNF) : Nat :=
  match fiberPlan n f g with
  | none => enumQuotientQueries n (f++g)
  | some p => ((words (pivotCount p)).map fun w => enumFiberQueries p w f g).sum

theorem sum_map_const {α : Type} (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

/-- Across every fiber, each side is evaluated on exactly its
original observable cube cardinality, no product of the two ranks. -/
theorem enum_conditional_queries {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) :
    enumConditionalQueries n f g=2^observableRank n f+2^observableRank n g := by
  obtain ⟨p,ep⟩ := fiber_plan_exists hf hg
  obtain ⟨hh,_,_,_⟩ := fiber_plan_info hf hg ep
  let r := observableRank p.freeCount (fiberFormula p [] f)
  let s := observableRank p.freeCount (fiberFormula p [] g)
  have ⟨dr,ds⟩ := conditional_rank_dimensions hf hg ep []
  rw [enumConditionalQueries,ep]
  have eq : (words (pivotCount p)).map (fun w => enumFiberQueries p w f g)=
      (words (pivotCount p)).map (fun _ => 2^r+2^s) := by
    apply List.map_congr_left
    intro w _
    obtain ⟨a,b⟩ := conditional_rank_dimensions hf hg ep w
    have ra : observableRank p.freeCount (fiberFormula p w f)=r := by omega
    have rb : observableRank p.freeCount (fiberFormula p w g)=s := by omega
    rw [enumFiberQueries,enum_quotient_queries (fiber_formula_bounded hh w f),
      enum_quotient_queries (fiber_formula_bounded hh w g),ra,rb]
  change ((words (pivotCount p)).map (fun w => enumFiberQueries p w f g)).sum=_
  rw [eq,sum_map_const,ParityProjection.words_length,Nat.mul_add,←Nat.pow_add,←Nat.pow_add]
  rw [Nat.add_comm (pivotCount p) r,Nat.add_comm (pivotCount p) s]
  rw [show r+pivotCount p=observableRank n f from dr,show s+pivotCount p=observableRank n g from ds]

end PvsNP.CNF.Affine.Fourier
