import PvsNP.AffineCertificate

/-! Once an affine equation is known to be equivalent to a scope
group, that group need not be tested against every free-bit candidate.
Only the nonlinear residual is checked. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open Residual (satisfies)
open ParityProjection (words value)

def exactScope (cap n : Nat) (s : List Nat) (f : Formula) : Bool :=
  s.length≤cap && [false,true].any fun b => equalsRow n s (group s f) b

def nonlinear (cap n : Nat) (f : Formula) : Formula :=
  let solved := (scopes f).filter fun s => exactScope cap n s f
  f.filter fun c => !(solved.contains (scope c))

theorem exact_scope_witness {cap n : Nat} {f : Formula} {s : List Nat} {a : Nat → Bool}
    (hm : s∈scopes f) (h : exactScope cap n s f=true)
    (m : Model (extract cap n f) (read n a)) :
    satisfies a (group s f) := by
  obtain ⟨w,ex⟩ := Bool.and_eq_true_iff.mp h
  have width : s.length≤cap := of_decide_eq_true w
  obtain ⟨b,hb,he⟩ := List.any_eq_true.mp ex
  have hr : row n s b∈extract cap n f := by
    apply List.mem_flatMap.mpr
    refine ⟨s,hm,?_⟩
    simp only [extractGroup,width,ite_true,List.mem_map]
    exact ⟨b,List.mem_filter.mpr ⟨hb,equals_implies n _ _ _ he⟩,rfl⟩
  exact (equals_row_exact he a).mpr (m _ hr)

theorem nonlinear_exact {cap n : Nat} {f : Formula} {a : Nat → Bool}
    (m : Model (extract cap n f) (read n a)) :
    satisfies a (nonlinear cap n f) ↔ satisfies a f := by
  constructor
  · intro yes c hc
    by_cases h : scope c∈(scopes f).filter fun s => exactScope cap n s f
    · obtain ⟨hs,he⟩ := List.mem_filter.mp h
      exact exact_scope_witness hs he m c (List.mem_filter.mpr ⟨hc,by simp⟩)
    · apply yes c
      apply List.mem_filter.mpr
      refine ⟨hc,?_⟩
      cases e : ((scopes f).filter fun s => exactScope cap n s f).contains (scope c)
      · rfl
      · exact False.elim (h (List.contains_iff_mem.mp e))

  · intro yes c hc
    exact yes c (List.mem_filter.mp hc).1

theorem nonlinear_empty {cap n : Nat} {f : Formula}
    (h : fullyAffine cap n f=true) : nonlinear cap n f=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨orig,remain⟩ := List.mem_filter.mp hc
  have hs : scope c∈scopes f := by simp [scopes]; exact ⟨c,orig,rfl⟩
  have hi : exactScope cap n (scope c) f=true := List.all_eq_true.mp h _ hs
  have mem : scope c∈(scopes f).filter (fun s => exactScope cap n s f) :=
    List.mem_filter.mpr ⟨hs,hi⟩
  simp [mem] at remain

theorem nonlinear_length (cap n : Nat) (f : Formula) :
    (nonlinear cap n f).length≤f.length := List.length_filter_le _ _

def searchResidual (cap n : Nat) (p : Plan) (f : Formula) : Bool :=
  let g := nonlinear cap n f
  (words p.freeCount).any fun w => test g (value (p.run w))

theorem plan_model {cap n : Nat} {f : Formula} {p : Plan}
    (e : buildPlan n (extract cap n f)=some p) (w : Bits) :
    Model (extract cap n f) (read n (value (p.run w))) := by
  have q := plan_sound (extract_bounded cap n f) e
  rw [read_roundtrip n _ ((p.run_length w).trans q.1)]
  exact q.2 w

theorem search_residual_exact {cap n : Nat} {f : Formula} {p : Plan}
    (e : buildPlan n (extract cap n f)=some p) :
    searchResidual cap n p f=searchPlan p f := by
  apply Bool.eq_iff_iff.mpr
  simp only [searchResidual,searchPlan,List.any_eq_true]
  constructor <;> rintro ⟨w,hw,h⟩
  · exact ⟨w,hw,(test_exact _ _).mpr ((nonlinear_exact (plan_model e w)).mp ((test_exact _ _).mp h))⟩
  · exact ⟨w,hw,(test_exact _ _).mpr ((nonlinear_exact (plan_model e w)).mpr ((test_exact _ _).mp h))⟩

def residualSAT (cap budget n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    let g := nonlinear cap n f
    if test g (value (p.run [])) then true else
      if p.freeCount≤budget then
        (words p.freeCount).any fun w => test g (value (p.run w))
      else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f

theorem residual_sat_exact (cap budget n : Nat) (f : Formula) :
    residualSAT cap budget n f=planSAT cap budget n f := by
  unfold residualSAT planSAT
  split
  · rfl
  · cases e : buildPlan n (extract cap n f)
    · rfl
    · next p =>
      change (if test (nonlinear cap n f) (value (p.run [])) then true else
        if p.freeCount≤budget then searchResidual cap n p f
        else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f)=
        (if test f (value (p.run [])) then true else
        if p.freeCount≤budget then searchPlan p f
        else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f)
      have ev : test (nonlinear cap n f) (value (p.run []))=test f (value (p.run [])) := by
        apply Bool.eq_iff_iff.mpr
        rw [test_exact,test_exact]
        exact nonlinear_exact (plan_model e [])
      rw [ev,search_residual_exact e]

def decideResidual (cap budget : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  residualSAT cap budget (compactNames g).length (compactCNF g)

theorem decide_residual_correct (cap budget : Nat) (f : Formula) :
    decideResidual cap budget f=true ↔ Satisfiable f := by
  unfold decideResidual
  rw [residual_sat_exact]
  exact decide_correct cap budget f

end PvsNP.CNF.Affine
