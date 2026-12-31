import PvsNP.AffineOrder

/-! Connect canonical signed affine contraction to the original CNF
semantics. All three counting variants are exact. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine

def frontierResidual (cap n : Nat) (p : Plan) (f : Formula) : Int :=
  Frontier.count p.freeCount [] (compileForms p.forms (nonlinear cap n f))

def orderedResidual (cap n : Nat) (p : Plan) (f : Formula) : Int :=
  orderedCount p.freeCount [] (compileForms p.forms (nonlinear cap n f))

theorem frontier_residual_exact (cap n : Nat) (p : Plan) (f : Formula) :
    frontierResidual cap n p f=Int.ofNat (countResidual cap n p f) :=
  Frontier.count_exact (by simp [Bounded]) (compiled_forms_bounded p _)

theorem ordered_residual_exact (cap n : Nat) (p : Plan) (f : Formula) :
    orderedResidual cap n p f=Int.ofNat (countResidual cap n p f) :=
  ordered_count_exact (by simp [Bounded]) (compiled_forms_bounded p _)

theorem ordered_residual_cube {cap n : Nat} {f : Formula} {p : Plan}
    (e : buildPlan n (extract cap n f)=some p) :
    orderedResidual cap n p f=BooleanPolynomial.cubeCount n f :=
  (ordered_residual_exact cap n p f).trans (count_residual_cube_count e)

def frontierSAT (cap n : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    if test f (ParityProjection.value (p.run [])) then true
    else orderedResidual cap n p f>0

theorem frontier_sat_correct {cap n : Nat} {f : Formula} (h : BooleanPolynomial.Bounded n f) :
    frontierSAT cap n f=true ↔ Satisfiable f := by
  unfold frontierSAT
  split
  next yes =>
    rcases Bool.or_eq_true_iff.mp yes with m | m
    · exact ⟨fun _ => ⟨_,(test_exact _ _).mp m⟩,fun _ => rfl⟩
    · exact ⟨fun _ => ⟨_,(test_exact _ _).mp m⟩,fun _ => rfl⟩
  next no =>
    cases e : buildPlan n (extract cap n f)
    · simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,m⟩
      exact plan_inconsistent (extract_bounded cap n f) (read_length n a) (extract_sound m) e
    · next p =>
      change (if test f (ParityProjection.value (p.run [])) then true else (orderedResidual cap n p f>0 : Bool))=true ↔ Satisfiable f
      split
      next yes => exact ⟨fun _ => ⟨_,(test_exact _ _).mp yes⟩,fun _ => rfl⟩
      next no =>
        rw [decide_eq_true_eq,ordered_residual_cube e]
        exact BooleanPolynomial.cubeCount_sat h

def decideFrontier (cap : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  frontierSAT cap (compactNames g).length (compactCNF g)

theorem decide_frontier_correct (cap : Nat) (f : Formula) :
    decideFrontier cap f=true ↔ Satisfiable f :=
  (frontier_sat_correct (compact_bounded _)).trans
    ((compact_sat _).trans (DecisionSimplify.preprocess_sat f))

end PvsNP.CNF.Affine
