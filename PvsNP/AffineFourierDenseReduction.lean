import PvsNP.AffineFourierUnitPass

/-! The dense rank obstruction disappears under exact semantic
reduction. Every size of the ordered-pair family is mapped to the
zero-dimensional cube with no residual clauses. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem reduced_tautology_empty {n : Nat} {f : FormCNF} (hf : FormBounded n f)
    (h : ∀ a : Bits,a.length=n → testForms f a=true) : reducedFormula n f=[] := by
  have empty : Union.events n (foldFormula f)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s hs
    have hv := Union.events_valid (fold_formula_bounded hf) s hs
    obtain ⟨a,len,m⟩ := valid_has_model hv
    have e : Union.hit (Union.events n (foldFormula f)) a=true :=
      List.any_eq_true.mpr ⟨s,hs,(system_test_exact _ _).mpr m⟩
    rw [Union.events_exact (fold_formula_bounded hf) len,fold_formula_exact,h a len] at e
    contradiction
  simp [reducedFormula,empty,Union.clauses]

theorem dense_unit_mem {n : Nat} {s : Bits} (hs : s∈unitSeeds n) :
    (s,false)∈unitRows (allEdges (unitSeeds n)) := by
  apply List.mem_filterMap.mpr
  refine ⟨edgeClause s s,edge_mem.mpr ⟨s,hs,s,hs,rfl⟩,?_⟩
  simp [unitOf,edgeClause]

theorem dense_unit_zero {n : Nat} {a : Bits} (len : a.length=n)
    (m : Model (unitRows (allEdges (unitSeeds n))) a) :
    a=List.replicate n false :=
  units_zero_word len (fun s hs => m (s,false) (dense_unit_mem hs))

theorem dense_base_exists (n : Nat) :
    ∃ s,unitBase n [] (allEdges (unitSeeds n))=some s ∧
      s.Valid n ∧ s.key.free=0 ∧ s.key.run []=List.replicate n false := by
  let f := allEdges (unitSeeds n)
  have hf : FormBounded n f := coordinate_formula_bounded (dense_coordinate (fun _ h => h))
  have hr := unit_rows_bound hf
  have yes := (dense_test_exact (by simp : (List.replicate n false).length=n)).mpr rfl
  have m : Model (unitRows f) (List.replicate n false) :=
    (system_test_exact _ _).mp (unit_rows_implied yes)
  cases e : unitBase n [] f with
  | none =>
    exact False.elim (normalize_space_none hr e _ (by simp) m)
  | some s =>
    obtain ⟨hv,eq,_⟩ := normalize_space_valid hr e
    have ze : (models n s).Perm [List.replicate n false] := by
      apply (List.perm_ext_iff_of_nodup (models_nodup n s) (by simp)).mpr
      intro a
      rw [mem_models,List.mem_singleton]
      constructor
      · rintro ⟨len,ma⟩
        exact dense_unit_zero len ((eq a len).mp ma)
      · intro h
        subst a
        exact ⟨by simp,(eq _ (by simp)).mpr m⟩
    have dim := ze.length_eq
    rw [models_length hv] at dim
    have dz : s.key.free=0 := by
      have h : (2:Nat)^s.key.free=2^0 := dim
      have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq h)
      omega
    have qm := key_run_model hv [] (by simp [dz])
    exact ⟨s,rfl,hv,dz,dense_unit_zero qm.1 ((eq _ qm.1).mp qm.2)⟩

theorem dense_unit_rebase (n : Nat) :
    ∃ r,unitRebase n [] (allEdges (unitSeeds n))=some r ∧
      r.Valid n ∧ r.base.key.free=0 ∧ r.formula=[] ∧
      r.base.key.run []=List.replicate n false := by
  obtain ⟨s,e,hv,z,run⟩ := dense_base_exists n
  let f := allEdges (unitSeeds n)
  have empty : reducedFormula s.key.free (pullFormula s f)=[] := by
    apply reduced_tautology_empty (pull_formula_bounded hv f)
    intro a len
    have eq : a=[] := List.length_eq_zero_iff.mp (len.trans z)
    subst a
    rw [pull_formula_exact,run]
    exact (dense_test_exact (by simp)).mpr rfl
  refine ⟨⟨s,reducedFormula s.key.free (pullFormula s f)⟩,?_,
    ⟨hv,reduced_formula_bounded (pull_formula_bounded hv f)⟩,z,empty,run⟩
  simp [unitRebase,e,f]

end PvsNP.CNF.Affine.Fourier
