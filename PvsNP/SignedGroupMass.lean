import PvsNP.SignedGroupBounds

/-! The grouped frontier does not hide large coefficient encodings:
absolute mass rises by at most 2 per processed clause and by at most
2 per projected variable. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def gMass : GroupFrontier → Nat
  | [] => 0
  | e::es => e.2.natAbs+gMass es

theorem g_add_mass (e : GroupEntry) (fs : GroupFrontier) :
    gMass (gAdd e fs)≤e.2.natAbs+gMass fs := by
  induction fs with
  | nil => simp [gAdd,gMass]
  | cons a as ih =>
    unfold gAdd
    split
    · simp only [gMass]
      have h := Int.natAbs_add_le a.2 e.2
      omega
    · simp only [gMass]
      omega

theorem g_consolidate_mass (fs : GroupFrontier) :
    gMass (gConsolidate fs)≤gMass fs := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.le_trans (g_add_mass e _) (Nat.add_le_add_left ih _)

theorem g_filter_mass (p : GroupEntry → Bool) (fs : GroupFrontier) :
    gMass (fs.filter p)≤gMass fs := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons e es ih => cases h : p e <;> simp [gMass,h] <;> omega

theorem g_compact_mass (fs : GroupFrontier) : gMass (gCompact fs)≤gMass fs :=
  Nat.le_trans (g_filter_mass _ _) (g_consolidate_mass fs)

theorem g_raw_mass (fs : GroupFrontier) :
    gMass (gRawStep fs)=2*gMass fs := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    change e.2.natAbs+((-e.2).natAbs+gMass (gRawStep es))=2*(e.2.natAbs+gMass es)
    rw [Int.natAbs_neg,ih]
    omega

theorem g_advance_mass (fs : GroupFrontier) : gMass (gAdvance fs)≤2*gMass fs :=
  Nat.le_trans (g_compact_mass _) (Nat.le_of_eq (g_raw_mass fs))

theorem hist_weight_bound (h : Histogram) : (h.value 1 1).natAbs≤2^h.size := by
  unfold Histogram.value
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  change 0^h.empty*1^h.onlyFalse*1^h.onlyTrue*2^h.both≤2^h.size
  simp only [Nat.one_pow,Nat.mul_one]
  have z : 0^h.empty≤1 := by
    cases e : h.empty <;> simp
  have t := Nat.mul_le_mul_right (2^h.both) z
  simp only [Nat.one_mul] at t
  exact Nat.le_trans t (Nat.pow_le_pow_right (by decide) (by simp [Histogram.size]))

theorem group_expired_budget (gs : Groups) :
    (expiredWeight gs).natAbs*2^(shapeSize (shapeProject (shape gs)))≤2^(shapeSize (shape gs)) := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    cases h : inactive g.1
    · have e : expiredWeight (g::gs)=expiredWeight gs := by
        simp [expiredWeight,h]
      have f : shapeProject (shape (g::gs))=(g.1,g.2.size)::shapeProject (shape gs) := by
        simp [shapeProject,shape,h]
      rw [e,f]
      change (expiredWeight gs).natAbs*2^(g.2.size+shapeSize (shapeProject (shape gs)))≤
        2^(g.2.size+shapeSize (shape gs))
      rw [Nat.pow_add,Nat.pow_add,Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ ih
    · have e : expiredWeight (g::gs)=g.2.value 1 1*expiredWeight gs := by
        simp [expiredWeight,h]
      have f : shapeProject (shape (g::gs))=shapeProject (shape gs) := by
        simp [shapeProject,shape,h]
      rw [e,f,Int.natAbs_mul,Nat.mul_assoc]
      change _≤2^(g.2.size+shapeSize (shape gs))
      rw [Nat.pow_add]
      exact Nat.mul_le_mul (hist_weight_bound g.2) ih

theorem g_map_project_budget {s : Shape} {fs : GroupFrontier} (h : HasShape s fs) :
    gMass (fs.map gProjectEntry)*2^(shapeSize (shapeProject s))≤gMass fs*2^(shapeSize s) := by
  induction fs with
  | nil => simp [gMass]
  | cons e es ih =>
    have b := group_expired_budget e.1
    rw [h e (by simp)] at b
    have t := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,gMass,gProjectEntry,Int.natAbs_mul,Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left e.2.natAbs b) t

theorem g_project_budget {s : Shape} {fs : GroupFrontier} (h : HasShape s fs) :
    gMass (gProject fs)*2^(shapeSize (shapeProject s))≤gMass fs*2^(shapeSize s) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (g_compact_mass _)) (g_map_project_budget h)

theorem g_stage_mass_budget (rs : List Row) (k : Nat) :
    gMass (gStage rs k)*2^(shapeSize (stageShape rs k))≤2^(rs.length+k) := by
  induction k with
  | zero =>
    have h : HasShape (shape (groupRows rs (fullDomains rs))) (gInitial rs) := by
      intro e he
      simp [gInitial] at he
      subst e
      rfl
    have b := g_project_budget h
    rw [group_rows_size] at b
    simpa [gStage,stageShape,gInitial,gMass] using b
  | succ k ih =>
    let s := stageShape rs k
    let fs := gStage rs k
    have h := g_advance_shape (g_stage_shape rs k)
    have b := g_project_budget h
    rw [shape_step_size] at b
    change gMass (gProject (gAdvance fs))*2^(shapeSize (shapeProject (shapeStep s)))≤_
    calc
      _≤gMass (gAdvance fs)*2^(shapeSize s) := b
      _≤(2*gMass fs)*2^(shapeSize s) := Nat.mul_le_mul_right _ (g_advance_mass fs)
      _=2*(gMass fs*2^(shapeSize s)) := Nat.mul_assoc ..
      _≤2*2^(rs.length+k) := Nat.mul_le_mul_left 2 ih
      _=2^(rs.length+(k+1)) := by rw [←Nat.add_assoc,Nat.pow_succ]; exact Nat.mul_comm ..

theorem g_coefficient_le_mass {e : GroupEntry} {fs : GroupFrontier} (h : e∈fs) :
    e.2.natAbs≤gMass fs := by
  induction fs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [gMass]
    · have t := ih h
      simp only [gMass]
      omega

theorem grouped_coefficient_bound (rs : List Row) (k : Nat) {e : GroupEntry}
    (h : e∈gStage rs k) : e.2.natAbs≤2^(rs.length+k) := by
  have b := g_stage_mass_budget rs k
  have z : 1≤2^(shapeSize (stageShape rs k)) := Nat.one_le_pow _ _ (by decide)
  simpa using Nat.le_trans (Nat.mul_le_mul (g_coefficient_le_mass h) z) b

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
