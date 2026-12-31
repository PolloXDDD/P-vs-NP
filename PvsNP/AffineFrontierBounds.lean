import PvsNP.AffineFrontier

/-! Bound signed coefficients without unit-cost assumptions on large
integers and certify that every surviving key is unique. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Frontier

def mass : State → Nat
  | [] => 0
  | t::ts => t.2.natAbs+mass ts

theorem mass_append (s t : State) : mass (s++t)=mass s+mass t := by
  induction s with
  | nil => simp [mass]
  | cons u us ih => simp only [List.cons_append,mass,ih]; omega

theorem insert_mass (t : Entry) (s : State) : mass (insert t s)≤t.2.natAbs+mass s := by
  induction s with
  | nil => simp [insert,mass]
  | cons u us ih =>
    unfold insert
    split
    · simp only [mass]
      have h := Int.natAbs_add_le u.2 t.2
      omega
    · simp only [mass]
      omega

theorem consolidate_mass (s : State) : mass (consolidate s)≤mass s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have h := insert_mass t (consolidate ts)
    simp only [consolidate,mass]
    omega

theorem filter_mass (s : State) : mass (s.filter nonzero)≤mass s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    cases e : nonzero t <;> simp [e,mass] <;> omega

theorem compact_mass (s : State) : mass (compact s)≤mass s :=
  Nat.le_trans (filter_mass _) (consolidate_mass _)

theorem branch_mass (n : Nat) (rs : System) (t : Entry) :
    mass (branch n rs t)≤2*t.2.natAbs := by
  unfold branch
  cases intersect n t.1 rs <;> simp [mass,Int.natAbs_neg] <;> omega

theorem expand_mass (n : Nat) (rs : System) (s : State) :
    mass (expand n rs s)≤2*mass s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change mass (branch n rs t++expand n rs ts)≤2*(t.2.natAbs+mass ts)
    rw [mass_append]
    have le := branch_mass n rs t
    omega

theorem step_mass (n : Nat) (c : List FormLiteral) (s : State) :
    mass (step n c s)≤2*mass s :=
  Nat.le_trans (compact_mass _) (expand_mass n _ s)

theorem iterate_mass (n : Nat) (f : FormCNF) (s : State) :
    mass (iterate n f s)≤2^f.length*mass s := by
  induction f generalizing s with
  | nil => simp [iterate]
  | cons c f ih =>
    have h := Nat.mul_le_mul_left (2^f.length) (step_mass n c s)
    exact Nat.le_trans (ih _) (by simpa [Nat.pow_succ,Nat.mul_assoc] using h)

theorem initial_mass (n : Nat) (rs : System) : mass (initial n rs)≤1 := by
  unfold initial
  cases normalizeSpace n rs <;> simp [mass]

theorem coeff_le_mass {s : State} {t : Entry} (h : t∈s) : t.2.natAbs≤mass s := by
  induction s with
  | nil => contradiction
  | cons u us ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [mass]
    · have le := ih hm
      simp only [mass]
      omega

theorem coefficient_bound {n : Nat} {f : FormCNF} {rs : System} {t : Entry}
    (h : t∈iterate n f (initial n rs)) : t.2.natAbs≤2^f.length := by
  have le := Nat.le_trans (coeff_le_mass h) (iterate_mass n f (initial n rs))
  exact Nat.le_trans le (by simpa using Nat.mul_le_mul_left (2^f.length) (initial_mass n rs))

def Unique (s : State) : Prop := s.Pairwise (fun t u => t.1.key≠u.1.key)

theorem insert_key_origin {s : State} {t u : Entry} (h : u∈insert t s) :
    u.1.key=t.1.key ∨ ∃ v∈s,u.1.key=v.1.key := by
  induction s with
  | nil => simp [insert] at h; subst u; exact .inl rfl
  | cons v vs ih =>
    unfold insert at h
    split at h
    next eq =>
      rcases List.mem_cons.mp h with e | hm
      · exact .inl ((congrArg (fun x : Entry => x.1.key) e).trans eq)
      · exact .inr ⟨u,by simp [hm],rfl⟩
    next ne =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact .inr ⟨u,by simp,rfl⟩
      · rcases ih hm with e | ⟨z,hz,e⟩
        · exact .inl e
        · exact .inr ⟨z,by simp [hz],e⟩

theorem insert_unique {s : State} (h : Unique s) (t : Entry) : Unique (insert t s) := by
  induction s with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    unfold insert
    split
    · exact List.pairwise_cons.mpr ⟨head,tail⟩
    next ne =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro v hv
      rcases insert_key_origin hv with e | ⟨z,hz,e⟩
      · exact fun same => ne (same.trans e)
      · exact fun same => head z hz (same.trans e)

theorem consolidate_unique (s : State) : Unique (consolidate s) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons t ts ih => exact insert_unique ih t

theorem compact_unique (s : State) : Unique (compact s) :=
  (consolidate_unique s).filter nonzero

theorem compact_nonzero {s : State} {t : Entry} (h : t∈compact s) : t.2≠0 := by
  simpa [nonzero] using (List.mem_filter.mp h).2

theorem insert_length (t : Entry) (s : State) : (insert t s).length≤s.length+1 := by
  induction s with
  | nil => simp [insert]
  | cons u us ih => unfold insert; split <;> simp only [List.length_cons] <;> omega

theorem consolidate_length (s : State) : (consolidate s).length≤s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have le := insert_length t (consolidate ts)
    simp only [consolidate,List.length_cons]
    omega

theorem compact_length (s : State) : (compact s).length≤s.length :=
  Nat.le_trans (List.length_filter_le _ _) (consolidate_length _)

end PvsNP.CNF.Affine.Frontier
