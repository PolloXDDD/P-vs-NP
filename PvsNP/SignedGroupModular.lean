import PvsNP.SignedGroupMass
import PvsNP.BooleanResidues

/-! Modular coefficients can be reduced after each grouped projection.
In particular, a state with coefficient divisible by the modulus can be
discarded safely for that modulus. This does not preserve exact counts
over the integers unless sufficient modulus information is retained. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
open BooleanPolynomial (Congruent congr_add congr_mul countModulus countScale
  cubeCount cubeCount_modelCount cubeCount_sat cubeCount_nonneg cubeCount_lt_modulus
  Bounded modulus_pos)

def gResidueEntry (p : Int) (e : GroupEntry) : GroupEntry := (e.1,e.2%p)

def gReduce (p : Int) (fs : GroupFrontier) : GroupFrontier :=
  (fs.map (gResidueEntry p)).filter gLive

theorem g_residue_linear (p : Int) (f : Groups → Int) (fs : GroupFrontier) :
    Congruent p (gLinear f (fs.map (gResidueEntry p))) (gLinear f fs) := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,gLinear,gResidueEntry]
    apply congr_add _ ih
    apply congr_mul _ (show Congruent p (f e.1) (f e.1) from rfl)
    exact Int.emod_emod _ _

theorem g_reduce_exact (p : Int) (m : Nat) (fs : GroupFrontier) :
    Congruent p (gLinear (groupSigned m) (gReduce p fs))
      (gLinear (groupSigned m) fs) := by
  rw [gReduce,g_filter_linear]
  exact g_residue_linear p _ fs

theorem g_reduce_key {p : Int} {fs : GroupFrontier} {e : GroupEntry}
    (h : e∈gReduce p fs) : ∃ a∈fs,e.1=a.1 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨a,ha,rfl⟩

theorem g_reduce_aligned {p : Int} {m : Nat} {fs : GroupFrontier}
    (h : GAligned m fs) : GAligned m (gReduce p fs) := by
  intro e he
  obtain ⟨a,ha,eqa⟩ := g_reduce_key he
  rw [eqa]
  exact h a ha

theorem g_reduce_shape {p : Int} {s : Shape} {fs : GroupFrontier}
    (h : HasShape s fs) : HasShape s (gReduce p fs) := by
  intro e he
  obtain ⟨a,ha,eqa⟩ := g_reduce_key he
  rw [eqa]
  exact h a ha

theorem g_reduce_range {p : Int} (hp : 0<p) {fs : GroupFrontier} {e : GroupEntry}
    (h : e∈gReduce p fs) : 0<e.2 ∧ e.2<p := by
  have live := (List.mem_filter.mp h).2
  have ne : e.2≠0 := by
    simp only [gLive,Bool.and_eq_true,bne_iff_ne] at live
    exact live.1
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  have h0 := Int.emod_nonneg a.2 (by omega : p≠0)
  have h1 := Int.emod_lt_of_pos a.2 hp
  change a.2%p≠0 at ne
  change 0<a.2%p ∧ a.2%p<p
  omega

def gModStep (p : Int) (fs : GroupFrontier) : GroupFrontier :=
  gReduce p (gProject (gAdvance fs))

theorem g_mod_step_aligned {p : Int} {m : Nat} {fs : GroupFrontier}
    (h : GAligned (m+1) fs) : GAligned m (gModStep p fs) :=
  g_reduce_aligned (g_project_aligned (g_advance_aligned h))

theorem g_mod_step_exact (p : Int) {m : Nat} {fs : GroupFrontier}
    (h : GAligned (m+1) fs) :
    Congruent p (gLinear (groupSigned m) (gModStep p fs))
      (gLinear (groupSigned (m+1)) fs) := by
  have e := g_reduce_exact p m (gProject (gAdvance fs))
  rw [g_project_exact (g_advance_aligned h),g_advance_exact h] at e
  exact e

def gModRun (p : Int) : Nat → GroupFrontier → Int
  | 0,fs => gLinear groupWeight fs%p
  | m+1,fs => gModRun p m (gModStep p fs)

theorem g_mod_run_exact (p : Int) {m : Nat} {fs : GroupFrontier} (h : GAligned m fs) :
    gModRun p m fs=gLinear (groupSigned m) fs%p := by
  induction m generalizing fs with
  | zero => rw [gModRun,g_zero_exact h]
  | succ m ih =>
    rw [gModRun,ih (g_mod_step_aligned h)]
    exact g_mod_step_exact p h

def groupedModCount (p : Int) (m : Nat) (rs : List Row) : Int :=
  gModRun p m (gReduce p (gProject (gInitial rs)))

theorem grouped_mod_count_exact (p : Int) {m : Nat} {rs : List Row} (h : Rectangular m rs) :
    groupedModCount p m rs=groupedProjectedCount m rs%p := by
  unfold groupedModCount groupedProjectedCount
  have a := g_project_aligned (g_initial_aligned h)
  rw [g_mod_run_exact p (g_reduce_aligned a),g_projected_run_exact a]
  exact g_reduce_exact p m _

theorem grouped_mod_modelCount (p : Int) {n : Nat} {f : Formula} (h : Bounded n f) :
    groupedModCount p f.length (compile f (List.range n))=cubeCount n f%p := by
  rw [grouped_mod_count_exact p (compile_rectangular f _),
    grouped_projected_count_exact (compile_rectangular f _),
    group_count_exact (compile_rectangular f _),fastCount_exact (compile_rectangular f _),
    algebraic_exact (compile_rectangular f _),cubeCount_modelCount h]

theorem grouped_mod_recover {n : Nat} {f : Formula} (h : Bounded n f) :
    groupedModCount (countModulus n) f.length (compile f (List.range n))=cubeCount n f := by
  rw [grouped_mod_modelCount _ h,Int.emod_eq_of_lt
    (cubeCount_nonneg n f) (cubeCount_lt_modulus n f)]

theorem grouped_mod_sat {n : Nat} {f : Formula} (h : Bounded n f) :
    0<groupedModCount (countModulus n) f.length (compile f (List.range n)) ↔ Satisfiable f := by
  rw [grouped_mod_recover h,cubeCount_sat h]

def gModStage (p : Int) (rs : List Row) : Nat → GroupFrontier
  | 0 => gReduce p (gProject (gInitial rs))
  | k+1 => gModStep p (gModStage p rs k)

theorem g_mod_stage_shape (p : Int) (rs : List Row) (k : Nat) :
    HasShape (stageShape rs k) (gModStage p rs k) := by
  induction k with
  | zero =>
    apply g_reduce_shape
    apply g_project_shape
    intro e he
    simp [gInitial] at he
    subst e
    rfl
  | succ k ih =>
    exact g_reduce_shape (g_project_shape (g_advance_shape ih))

theorem g_mod_stage_range {p : Int} (hp : 0<p) (rs : List Row) (k : Nat)
    {e : GroupEntry} (h : e∈gModStage p rs k) : 0<e.2 ∧ e.2<p := by
  cases k <;> exact g_reduce_range hp h

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
