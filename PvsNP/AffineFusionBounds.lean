import PvsNP.AffineParallel

/-! Structural guarantees of the new contraction. In particular,
an arbitrary conjunction of single affine predicates uses at most
one canonical space, without expiring or reordering coordinates. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Frontier

theorem branch_length_pos (n : Nat) (rs : System) (t : Entry) :
    0<(branch n rs t).length := by
  unfold branch
  cases intersect n t.1 rs <;> simp

theorem best_branch_single (n : Nat) (rs : System) (t : Entry) (h : rs.length≤1) :
    (bestBranch n rs t).length≤1 := by
  have direct : (directBranch n rs t).length≤1 := by
    rw [directBranch,List.length_map]
    exact Nat.le_trans (reject_rows_length n t.1 rs) h
  have le : (directBranch n rs t).length≤(branch n rs t).length := by
    have q := branch_length_pos n rs t
    omega
  have guard : (rs.length≤2 || t.1.key.free≤2)=true := by
    simp [show rs.length≤2 by omega]
  unfold bestBranch
  simp only [guard,ite_true]
  simp only [le,ite_true]
  exact direct

theorem expand_single_length (n : Nat) (rs : System) (s : State) (h : rs.length≤1) :
    (fusedExpand n rs s).length≤s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change (bestBranch n rs t++fusedExpand n rs ts).length≤(t::ts).length
    rw [List.length_append,List.length_cons]
    have le := best_branch_single n rs t h
    omega

theorem fused_step_unit_length (n : Nat) (c : List FormLiteral) (s : State) (h : c.length≤1) :
    (fusedStep n c s).length≤s.length :=
  Nat.le_trans (compress_length _ _) (expand_single_length n _ s (by simpa [falseRows] using h))

def UnitForms (f : FormCNF) : Prop := ∀ c∈f,c.length≤1

theorem fused_iterate_units_length (n : Nat) (f : FormCNF) (s : State) (h : UnitForms f) :
    (fusedIterate n f s).length≤s.length := by
  induction f generalizing s with
  | nil => exact Nat.le_refl _
  | cons c f ih =>
    exact Nat.le_trans (ih _ (fun d hd => h d (by simp [hd])))
      (fused_step_unit_length n c s (h c (by simp)))

def fusedTrace (n : Nat) : FormCNF → State → List State
  | [],s => [s]
  | c::f,s => s::fusedTrace n f (fusedStep n c s)

theorem unit_trace_one (n : Nat) (f : FormCNF) (s : State) (h : UnitForms f)
    (le : s.length≤1) : ∀ t∈fusedTrace n f s,t.length≤1 := by
  induction f generalizing s with
  | nil =>
    intro t ht
    have e : t=s := by simpa [fusedTrace] using ht
    subst t
    exact le
  | cons c f ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact le
    · exact ih _ (fun d hd => h d (by simp [hd]))
        (Nat.le_trans (fused_step_unit_length n c s (h c (by simp))) le) t hm

theorem initial_length_le (n : Nat) (rs : System) : (initial n rs).length≤1 := by
  unfold initial
  cases normalizeSpace n rs <;> simp

/-- Includes inconsistent unit systems: the frontier may become empty. -/
theorem arbitrary_affine_units_one (n : Nat) (rs : System) (f : FormCNF) (h : UnitForms f) :
    ∀ t∈fusedTrace n f (initial n rs),t.length≤1 :=
  unit_trace_one n f _ h (initial_length_le n rs)

theorem fused_iterate_mass (n : Nat) (f : FormCNF) (s : State) :
    mass (fusedIterate n f s)≤2^f.length*mass s := by
  induction f generalizing s with
  | nil => simp [fusedIterate]
  | cons c f ih =>
    have h := Nat.mul_le_mul_left (2^f.length) (fused_step_mass n c s)
    exact Nat.le_trans (ih _) (by simpa [Nat.pow_succ,Nat.mul_assoc] using h)

theorem fused_coeff_bound {n : Nat} {f : FormCNF} {rs : System} {t : Entry}
    (h : t∈fusedIterate n f (initial n rs)) : t.2.natAbs≤2^f.length := by
  have le := Nat.le_trans (coeff_le_mass h) (fused_iterate_mass n f (initial n rs))
  exact Nat.le_trans le (by simpa using Nat.mul_le_mul_left (2^f.length) (initial_mass n rs))

theorem fused_project_mass (n : Nat) (s : State) : mass (fusedProject n s)≤2*mass s :=
  Nat.le_trans (compress_mass _ _) (project_mass _ _)

theorem fuse_loop_unique (n fuel : Nat) {s : State} (h : Unique s) :
    Unique (fuseLoop n fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold fuseLoop
    split
    · exact h
    · exact ih (compact_unique _)

theorem compress_unique (n : Nat) (s : State) : Unique (compress n s) :=
  fuse_loop_unique _ _ (compact_unique _)

theorem fuse_loop_nonzero (n fuel : Nat) {s : State} (h : ∀ t∈s,t.2≠0) :
    ∀ t∈fuseLoop n fuel s,t.2≠0 := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold fuseLoop
    split
    · exact h
    · exact ih (fun _ ht => compact_nonzero ht)

theorem compress_nonzero (n : Nat) (s : State) :
    ∀ t∈compress n s,t.2≠0 :=
  fuse_loop_nonzero _ _ (fun _ ht => compact_nonzero ht)

end PvsNP.CNF.Affine.Frontier
