import PvsNP.AffineFourierIndependentProfile

/-! The annihilator of the common frequency space contains both
original kernels. It provides the direction space of every
conditional fiber. Its dimension is exactly n minus cut rank. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def dualSpace (n : Nat) (b : Space) : Option Space :=
  normalizeSpace n (dualRows b)

theorem dual_zero (n : Nat) (b : Space) :
    Model (dualRows b) (List.replicate n false) := by
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  exact dot_right_zero _ _

theorem common_zero (n : Nat) (p q : Space) :
    Model (boundaryRows p q) (List.replicate n false) :=
  model_append.mpr ⟨dual_zero n p,dual_zero n q⟩

theorem dual_exists {n : Nat} {b : Space} (hb : b.Valid n) :
    ∃ h,dualSpace n b=some h ∧ h.Valid n ∧ Equiv n h.basis (dualRows b) := by
  cases e : dualSpace n b with
  | none => exact False.elim (normalize_space_none (dual_rows_bounded hb) e _ (by simp) (dual_zero n b))
  | some h =>
    obtain ⟨hv,eq,_⟩ := normalize_space_valid (dual_rows_bounded hb) e
    exact ⟨h,rfl,hv,eq⟩

theorem dual_dimension {n : Nat} {b h : Space} (hb : b.Valid n) (hh : h.Valid n)
    (zb : Model b.basis (List.replicate n false))
    (eh : Equiv n h.basis (dualRows b)) :
    h.key.free+b.key.free=n := by
  have e1 : Equiv n h.basis (boundaryRows b b) := by
    intro a len
    rw [boundaryRows,model_append,eh a len]
    exact ⟨fun m => ⟨m,m⟩,And.left⟩
  have e2 : Equiv n b.basis (b.basis++b.basis) := by
    intro a len
    rw [model_append]
    exact ⟨fun m => ⟨m,m⟩,And.left⟩
  have eq := boundary_dimension_identity hb hb hh hb zb zb e1 e2
  omega

theorem common_kernel_included {n : Nat} {p q b h : Space}
    (hp : p.Valid n) (hq : q.Valid n) (hb : b.Valid n)
    (eb : Equiv n b.basis (boundaryRows p q))
    (eh : Equiv n h.basis (dualRows b)) :
    Included n p h ∧ Included n q h := by
  constructor
  · intro a len mp
    apply (eh a len).mpr
    apply (dual_rows_exact hb).mpr
    apply (implied_row_iff hb).mpr
    intro s sl ms
    have c := ((boundary_rows_exact hp hq).mp ((eb s sl).mp ms)).1
    change dot a s=false
    rw [dot_symm]
    exact implied_row_sound hp len mp c
  · intro a len mq
    apply (eh a len).mpr
    apply (dual_rows_exact hb).mpr
    apply (implied_row_iff hb).mpr
    intro s sl ms
    have c := ((boundary_rows_exact hp hq).mp ((eb s sl).mp ms)).2
    change dot a s=false
    rw [dot_symm]
    exact implied_row_sound hq len mq c

theorem free_seed_zero (p : Plan) :
    freeSeed p (List.replicate p.width false)=List.replicate p.freeCount false := by
  induction p with
  | done => rfl
  | free t ih => simp [Plan.width,Plan.freeCount,List.replicate_succ,freeSeed,ih]
  | pivot r t ih => simp [Plan.width,Plan.freeCount,List.replicate_succ,freeSeed,ih]

theorem homogeneous_seed_zero {n : Nat} {s : Space} (hs : s.Valid n)
    (hz : Model s.basis (List.replicate n false)) :
    s.key.run (List.replicate s.key.free false)=List.replicate n false := by
  obtain ⟨p,w,ep,wl,run⟩ := plan_complete hs.1 (by simp : (List.replicate n false).length=n) hz
  have width := (plan_sound hs.1 ep).1
  have eq := hs.2
  simp only [canonical,ep,Option.map_some,Option.some.injEq] at eq
  have ew : w=List.replicate p.freeCount false := by
    rw [←free_seed_run p wl,run,←width,free_seed_zero]
  rw [←eq]
  change (signature p).run (List.replicate p.freeCount false)=_
  rw [signature_run p _ (by simp),←ew,run]

theorem homogeneous_row_offset {n : Nat} {s : Space} (hs : s.Valid n)
    (hz : Model s.basis (List.replicate n false)) (r : Row) :
    (rowForm s r).2=false := by
  have eq := row_form_eval s r (List.replicate s.key.free false)
  rw [homogeneous_seed_zero hs hz,dot_right_zero] at eq
  simpa [evalForm,dot_right_zero] using eq

end PvsNP.CNF.Affine.Fourier
