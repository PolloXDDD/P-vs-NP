import PvsNP.SignedGroupFrontier

/-! Eliminate expired row groups, absorbing their multiplicities into
the common scalar coefficient. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def liveGroups (gs : Groups) : Groups := gs.filter (fun g => !(inactive g.1))

def expiredWeight (gs : Groups) : Int :=
  ((gs.filter (fun g => inactive g.1)).map (fun g => g.2.value 1 1)).prod

theorem group_inactive_value {m : Nat} {g : Group}
    (r : g.1.1.length=m ∧ g.1.2.length=m) (h : inactive g.1=true)
    {s : Bits} (l : s.length=m) : groupValue g s=g.2.value 1 1 := by
  simp only [inactive,Bool.and_eq_true] at h
  have a := all_false_replicate h.1
  have b := all_false_replicate h.2
  rw [r.1,←l] at a
  rw [r.2,←l] at b
  simp [groupValue,a,b,disjoint_zero,indicator]

theorem group_projection_event {m : Nat} {gs : Groups} (r : GroupRect m gs)
    {s : Bits} (l : s.length=m) :
    groupEvent gs s=expiredWeight gs*groupEvent (liveGroups gs) s := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have t := ih (fun a ha => r a (by simp [ha]))
    change groupValue g s*groupEvent gs s=_
    cases b : inactive g.1
    · simp only [expiredWeight,liveGroups,List.filter_cons,b,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,List.map_cons,groupEvent,List.prod_cons]
      change groupValue g s*groupEvent gs s=expiredWeight gs*(groupValue g s*groupEvent (liveGroups gs) s)
      rw [t]
      ac_rfl
    · simp only [expiredWeight,liveGroups,List.filter_cons,b,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.prod_cons]
      change groupValue g s*groupEvent gs s=(g.2.value 1 1*expiredWeight gs)*groupEvent (liveGroups gs) s
      rw [group_inactive_value (r g (by simp)) b l,t,Int.mul_assoc]

theorem group_projection_signed {m : Nat} {gs : Groups} (h : GroupRect m gs) :
    groupSigned m gs=expiredWeight gs*groupSigned m (liveGroups gs) := by
  unfold groupSigned
  rw [←signed_mul]
  exact signed_congr m (fun s l => group_projection_event h l)

def gProjectEntry (e : GroupEntry) : GroupEntry := (liveGroups e.1,e.2*expiredWeight e.1)

def gProject (fs : GroupFrontier) : GroupFrontier := gCompact (fs.map gProjectEntry)

theorem g_project_aligned {m : Nat} {fs : GroupFrontier} (h : GAligned m fs) :
    GAligned m (gProject fs) := by
  intro e he
  obtain ⟨a,ha,eqa⟩ := g_compact_key he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [eqa]
  intro g hg
  exact h b hb g (List.mem_filter.mp hg).1

theorem g_project_exact {m : Nat} {fs : GroupFrontier} (h : GAligned m fs) :
    gLinear (groupSigned m) (gProject fs)=gLinear (groupSigned m) fs := by
  rw [gProject,g_compact_exact]
  induction fs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,gLinear,gProjectEntry,ih (fun a ha => h a (by simp [ha]))]
    rw [group_projection_signed (h e (by simp)),Int.mul_assoc]

def gProjectedRun : Nat → GroupFrontier → Int
  | 0,fs => gLinear groupWeight fs
  | m+1,fs => gProjectedRun m (gProject (gAdvance fs))

theorem g_projected_run_exact {m : Nat} {fs : GroupFrontier} (h : GAligned m fs) :
    gProjectedRun m fs=gLinear (groupSigned m) fs := by
  induction m generalizing fs with
  | zero => exact g_zero_exact h
  | succ m ih =>
    rw [gProjectedRun,ih (g_project_aligned (g_advance_aligned h)),
      g_project_exact (g_advance_aligned h),g_advance_exact h]

def groupedProjectedCount (m : Nat) (rs : List Row) : Int :=
  gProjectedRun m (gProject (gInitial rs))

theorem grouped_projected_count_exact {m : Nat} {rs : List Row} (h : Rectangular m rs) :
    groupedProjectedCount m rs=groupCount m rs := by
  rw [groupedProjectedCount,g_projected_run_exact (g_project_aligned (g_initial_aligned h)),
    g_project_exact (g_initial_aligned h),groupCount,g_run_exact (g_initial_aligned h)]

theorem grouped_projected_cnf (f : Formula) :
    0<groupedProjectedCount f.length (compile f (canonicalOrder f)) ↔ Satisfiable f := by
  rw [grouped_projected_count_exact (compile_rectangular f _)]
  exact group_count_cnf f

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
