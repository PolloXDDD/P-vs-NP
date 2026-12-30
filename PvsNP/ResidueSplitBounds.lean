import PvsNP.ResidueSplit

/-! Structural limits of the certified rank-one optimization.
A rank-one product must satisfy the diagonal identity over any ring;
testing candidates costs a finite number of boundary row probes. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable
open BooleanPolynomial (Congruent congr_mul)
open ParityProjection (words words_length)
open DecisionDiagram.Branching.CoverTable.Signed (sum_const)

theorem rank_one_necessary {p a00 a01 a10 a11 u0 u1 v0 v1 : Int}
    (h00 : Congruent p a00 (u0*v0)) (h01 : Congruent p a01 (u0*v1))
    (h10 : Congruent p a10 (u1*v0)) (h11 : Congruent p a11 (u1*v1)) :
    Congruent p (a00*a11) (a01*a10) := by
  have l := congr_mul h00 h11
  have r := congr_mul h01 h10
  have e : (u0*v0)*(u1*v1)=(u0*v1)*(u1*v0) := by ac_rfl
  rw [e] at l
  exact l.trans r.symm

theorem parity_table_rank_obstruction {p : Int} (hp : 1<p) :
    ¬ ∃ u0 u1 v0 v1 : Int,
      Congruent p 1 (u0*v0) ∧ Congruent p 0 (u0*v1) ∧
      Congruent p 0 (u1*v0) ∧ Congruent p 1 (u1*v1) := by
  rintro ⟨u0,u1,v0,v1,h00,h01,h10,h11⟩
  have h := rank_one_necessary h00 h01 h10 h11
  change 1%p=0%p at h
  rw [Int.emod_eq_of_lt (by decide : 0≤(1:Int)) hp,Int.zero_emod] at h
  contradiction

theorem pivot_candidates_count (p : Int) (t : Factor) :
    (pivotCandidates p t).length=2^t.scope.length*p.toNat := by
  simp [pivotCandidates,List.length_flatMap,words_length,sum_const]

theorem left_slice_rows (p : Int) (x : Nat) (t : Factor) (a : Assignment) :
    (leftSlice p x t a).rows.length=2 := by simp [leftSlice,tabulate_size]

theorem right_slice_rows (p : Int) (x : Nat) (t : Factor) (a : Assignment) (q : Int) :
    (rightSlice p x t a q).rows.length=2^(without x t).length := tabulate_size ..

theorem peel_length (p : Int) (xs : List Nat) (t : Factor) :
    (peel p xs t).length≤xs.length+1 := by
  induction xs generalizing t with
  | nil => simp [peel]
  | cons x xs ih =>
    unfold peel
    cases e : splitOne p x t with
    | none => have h := ih t; simp; omega
    | some z =>
      obtain ⟨l,r⟩ := z
      have h := ih r
      simp
      omega

theorem factorize_length (p : Int) (t : Factor) :
    (factorize p t).length≤t.scope.length+1 := peel_length ..

theorem split_one_contains {p : Int} {x : Nat} {t l r : Factor}
    (h : splitOne p x t=some (l,r)) : x∈t.scope := by
  unfold splitOne at h
  cases e : (pivotCandidates p t).find? (fun k =>
      (k.2*t.value (InterfaceTable.decode t.scope k.1))%p==1%p) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨w,q⟩ := z
    simp only [e] at h
    split at h
    next yes =>
      exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp yes).1
    next => contradiction

theorem peel_scope {p : Int} {xs : List Nat} {t f : Factor} {i : Nat}
    (hf : f∈peel p xs t) (hi : i∈f.scope) : i∈t.scope := by
  induction xs generalizing t with
  | nil =>
    simp [peel] at hf
    subst f
    exact hi
  | cons x xs ih =>
    unfold peel at hf
    cases e : splitOne p x t with
    | none => rw [e] at hf; exact ih hf
    | some z =>
      obtain ⟨l,r⟩ := z
      rw [e] at hf
      obtain ⟨ls,rs⟩ := split_one_scopes e
      rcases List.mem_cons.mp hf with e' | ht
      · subst f
        rw [ls] at hi
        have eq : i=x := by simpa using hi
        subst i
        exact split_one_contains e
      · have h := ih ht
        rw [rs] at h
        exact (List.mem_filter.mp h).1

theorem factorize_scope {p : Int} {t f : Factor} {i : Nat}
    (hf : f∈factorize p t) (hi : i∈f.scope) : i∈t.scope :=
  peel_scope hf hi

theorem step_split_scope {p : Int} {x i : Nat} {fs : List Factor}
    (h : i∈scopes (stepSplit p x fs)) : i∈scopes fs ∧ i≠x := by
  obtain ⟨t,ht,hi⟩ := mem_scopes.mp h
  rcases List.mem_append.mp ht with hnew | hout
  · have h := shrink_scope (factorize_scope hnew hi)
    exact step_scope (p := p) (x := x) (fs := fs)
      (mem_scopes.mpr ⟨project p x (bucket x fs),by simp [step],h⟩)
  · exact step_scope (p := p) (x := x) (fs := fs) (mem_scopes.mpr ⟨t,by simp [step,hout],hi⟩)

theorem step_split_count (p : Int) (x : Nat) (fs : List Factor) :
    (stepSplit p x fs).length≤fs.length+(shrink (project p x (bucket x fs))).scope.length+1 := by
  have a := factorize_length p (shrink (project p x (bucket x fs)))
  have b : (outside x fs).length≤fs.length := List.length_filter_le ..
  simp only [stepSplit,List.length_append]
  omega

end PvsNP.CNF.ResidueTable
