import PvsNP.SignedGroupProject

/-! The sequence of row types and their total multiplicities evolves
independently of the selected event and of every coefficient. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

abbrev Shape := List (Row × Nat)

def shape (gs : Groups) : Shape := gs.map (fun g => (g.1,g.2.size))

def shapeAdd (g : Row × Nat) : Shape → Shape
  | [] => [g]
  | a::as => if a.1=g.1 then (a.1,a.2+g.2)::as else a::shapeAdd g as

def shapeMerge : Shape → Shape
  | [] => []
  | g::gs => shapeAdd g (shapeMerge gs)

theorem shape_add (g : Group) (gs : Groups) :
    shape (addGroup g gs)=shapeAdd (g.1,g.2.size) (shape gs) := by
  induction gs with
  | nil => rfl
  | cons a as ih =>
    simp only [addGroup,shape,List.map_cons,shapeAdd]
    split
    · simp [hist_size_add]
    · exact congrArg ((a.1,a.2.size)::·) ih

theorem shape_merge (gs : Groups) :
    shape (mergeGroups gs)=shapeMerge (shape gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [mergeGroups,shape_add,ih]
    rfl

def shapeStep (s : Shape) : Shape :=
  shapeMerge (s.map fun g => (cutRow g.1,g.2))

theorem shape_step (gs : Groups) (b : Bool) :
    shape (groupStep b gs)=shapeStep (shape gs) := by
  rw [groupStep,shape_merge]
  unfold shapeStep shape
  congr 1
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro g _
  cases b <;> simp [stepGroup,hist_restrict_size]

def shapeProject (s : Shape) : Shape := s.filter (fun g => !(inactive g.1))

theorem shape_project (gs : Groups) :
    shape (liveGroups gs)=shapeProject (shape gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases b : inactive g.1 <;> simp [shape,liveGroups,shapeProject,b] at * <;> exact ih

def HasShape (s : Shape) (fs : GroupFrontier) : Prop :=
  ∀ e∈fs, shape e.1=s

theorem g_advance_shape {s : Shape} {fs : GroupFrontier} (h : HasShape s fs) :
    HasShape (shapeStep s) (gAdvance fs) := by
  intro e he
  obtain ⟨a,ha,eq⟩ := g_compact_key he
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rw [eq]
  rcases hm with rfl | rfl
  · rw [shape_step,h b hb]
  · rw [shape_step,h b hb]

theorem g_project_shape {s : Shape} {fs : GroupFrontier} (h : HasShape s fs) :
    HasShape (shapeProject s) (gProject fs) := by
  intro e he
  obtain ⟨a,ha,eq⟩ := g_compact_key he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [eq]
  change shape (liveGroups b.1)=_
  rw [shape_project,h b hb]

def gStage (rs : List Row) : Nat → GroupFrontier
  | 0 => gProject (gInitial rs)
  | k+1 => gProject (gAdvance (gStage rs k))

def stageShape (rs : List Row) : Nat → Shape
  | 0 => shapeProject (shape (groupRows rs (fullDomains rs)))
  | k+1 => shapeProject (shapeStep (stageShape rs k))

theorem g_stage_shape (rs : List Row) (k : Nat) :
    HasShape (stageShape rs k) (gStage rs k) := by
  induction k with
  | zero =>
    apply g_project_shape
    intro e he
    simp [gInitial] at he
    subst e
    rfl
  | succ k ih => exact g_project_shape (g_advance_shape ih)

theorem g_stage_rect {m : Nat} {rs : List Row} (rect : Rectangular m rs)
    (k : Nat) (h : k≤m) : GAligned (m-k) (gStage rs k) := by
  induction k with
  | zero => simpa [gStage] using g_project_aligned (g_initial_aligned rect)
  | succ k ih =>
    have e := ih (by omega)
    have eq : m-k=(m-(k+1))+1 := by omega
    rw [eq] at e
    exact g_project_aligned (g_advance_aligned e)

theorem g_stage_exact {m : Nat} {rs : List Row} (rect : Rectangular m rs)
    (k : Nat) (h : k≤m) :
    gLinear (groupSigned (m-k)) (gStage rs k)=groupCount m rs := by
  induction k with
  | zero =>
    rw [gStage,Nat.sub_zero,g_project_exact (g_initial_aligned rect),groupCount,
      g_run_exact (g_initial_aligned rect)]
  | succ k ih =>
    have e := g_stage_rect rect k (by omega)
    have eq : m-k=(m-(k+1))+1 := by omega
    rw [eq] at e
    have t := (g_project_exact (g_advance_aligned e)).trans (g_advance_exact e)
    rw [←eq] at t
    exact t.trans (ih (by omega))

theorem g_stage_final {m : Nat} {rs : List Row} (rect : Rectangular m rs) :
    gLinear groupWeight (gStage rs m)=groupCount m rs := by
  have e := g_stage_rect rect m (Nat.le_refl _)
  rw [Nat.sub_self] at e
  rw [g_zero_exact e]
  simpa using g_stage_exact rect m (Nat.le_refl _)

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
