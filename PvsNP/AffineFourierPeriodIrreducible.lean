import PvsNP.AffineFourierPeriodRank

/-! After quotienting by the full period space, no nonzero linear
translation symmetry remains. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem representative_xor {p : Plan} {a b : Bits}
    (ha : a.length=pivotCount p) (hb : b.length=pivotCount p) :
    representative p (addBits a b)=addBits (representative p a) (representative p b) := by
  induction p generalizing a b with
  | done => rfl
  | free t ih => simp [representative,addBits,ih ha hb]
  | pivot r t ih =>
    cases a with
    | nil => simp [pivotCount] at ha
    | cons x xs =>
      cases b with
      | nil => simp [pivotCount] at hb
      | cons y ys =>
        simp only [pivotCount,List.length_cons,Nat.add_right_cancel_iff] at ha hb
        simp [representative,addBits,ih ha hb]

theorem xor_swap_tail {a b c : Bits} (ab : a.length=b.length) (ac : a.length=c.length) :
    addBits (addBits a b) c=addBits (addBits a c) b := by
  induction a generalizing b c with
  | nil =>
    have eb : b=[] := List.length_eq_zero_iff.mp ab.symm
    have ec : c=[] := List.length_eq_zero_iff.mp ac.symm
    subst b; subst c; rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at ab
    | cons y ys =>
      cases c with
      | nil => simp at ac
      | cons z zs =>
        have e := ih (by simpa using ab) (by simpa using ac)
        simp only [addBits,List.cons.injEq,e,and_true]
        cases x <;> cases y <;> cases z <;> rfl

theorem semantic_quotient_period_lift {n : Nat} {f : FormCNF} {p : Plan} {k : Bits}
    (hf : FormBounded n f) (ep : buildPlan n (semanticRows n f)=some p)
    (h : SemanticPeriod (pivotCount p) (quotientFormula p f) k) :
    SemanticPeriod n f (representative p k) := by
  have width := (plan_sound (semantic_rows_bounded hf) ep).1
  refine ⟨(representative_length p k).trans width,fun a ha => ?_⟩
  let w := quotientSeed p a
  let v := freeSeed p a
  have hw : w.length=pivotCount p := pivot_seed_length p _
  have e : decodePair p w v=a := decode_pair_inverse p (ha.trans width.symm)
  rw [←e]
  have shift : addBits (decodePair p w v) (representative p k)=decodePair p (addBits w k) v := by
    unfold decodePair
    rw [representative_xor hw h.1]
    exact xor_swap_tail ((representative_length p w).trans (p.run_length v).symm)
      ((representative_length p w).trans (representative_length p k).symm)
  rw [shift,semantic_decoded hf ep,semantic_decoded hf ep,h.2 w hw]

theorem semantic_quotient_no_nonzero_period {n : Nat} {f : FormCNF} {p : Plan} {k : Bits}
    (hf : FormBounded n f) (ep : buildPlan n (semanticRows n f)=some p)
    (h : SemanticPeriod (pivotCount p) (quotientFormula p f) k) :
    k=List.replicate (pivotCount p) false := by
  have lifted := semantic_quotient_period_lift hf ep h
  have model := (semantic_period_iff hf lifted.1).mp lifted
  obtain ⟨q,v,eq,hv,run⟩ := plan_complete (semantic_rows_bounded hf) lifted.1 model
  have same : q=p := Option.some.inj (eq.symm.trans ep)
  subst q
  have vzero : v=List.replicate p.freeCount false := by
    rw [←free_seed_run p hv,run,free_seed_rep]
  obtain ⟨q,u,eq,hu,zero⟩ := plan_complete (semantic_rows_bounded hf)
    (by simp : (List.replicate n false).length=n) (spectral_zero n (semanticPoly n f))
  have same : q=p := Option.some.inj (eq.symm.trans ep)
  subst q
  have uzero : u=List.replicate p.freeCount false := by
    rw [←free_seed_run p hu,zero]
    have z : ∀ (p : Plan) (n : Nat), n=p.width →
        freeSeed p (List.replicate n false)=List.replicate p.freeCount false := by
      intro p
      induction p with
      | done => intro n hn; rfl
      | free t ih => intro n hn; subst n; simp [Plan.width,List.replicate_succ,freeSeed,Plan.freeCount,ih]
      | pivot r t ih => intro n hn; subst n; simp [Plan.width,List.replicate_succ,freeSeed,Plan.freeCount,ih]
    exact z p n (plan_sound (semantic_rows_bounded hf) ep).1.symm
  have eqrep : representative p k=List.replicate n false := by rw [←run,vzero,←uzero,zero]
  rw [←pivot_seed_rep p h.1,eqrep]
  have z : ∀ (p : Plan) (n : Nat), n=p.width →
      pivotSeed p (List.replicate n false)=List.replicate (pivotCount p) false := by
    intro p
    induction p with
    | done => intro n hn; rfl
    | free t ih => intro n hn; subst n; simp [Plan.width,List.replicate_succ,pivotSeed,pivotCount,ih]
    | pivot r t ih => intro n hn; subst n; simp [Plan.width,List.replicate_succ,pivotSeed,pivotCount,ih]
  exact z p n (plan_sound (semantic_rows_bounded hf) ep).1.symm

end PvsNP.CNF.Affine.Fourier
