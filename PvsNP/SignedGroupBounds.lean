import PvsNP.SignedGroupShape

/-! A fixed shape of g distinct remaining row types and multiplicities
n_i has at most product (n_i+1)^2 nonempty histogram keys. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def histCandidates (n : Nat) : List Histogram :=
  (List.range (n+1)).flatMap fun a =>
    (List.range (n+1)).map fun b => ⟨0,a,b,n-a-b⟩

theorem sum_const {α : Type} (xs : List α) (n : Nat) :
    (xs.map (fun _ => n)).sum=xs.length*n := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem hist_candidates_length (n : Nat) : (histCandidates n).length=(n+1)*(n+1) := by
  simp [histCandidates,List.length_flatMap,sum_const]

theorem hist_candidates_mem (h : Histogram) (e : h.empty=0) :
    h∈histCandidates h.size := by
  obtain ⟨z,a,b,c⟩ := h
  dsimp at e
  subst z
  have ha : a<a+b+c+1 := by omega
  have hb : b<a+b+c+1 := by omega
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by simpa [Histogram.size] using ha),?_⟩
  apply List.mem_map.mpr
  refine ⟨b,List.mem_range.mpr (by simpa [Histogram.size] using hb),?_⟩
  simp only [Histogram.size,Nat.zero_add]
  congr 1
  omega

def shapeWords : Shape → List Groups
  | [] => [[]]
  | g::gs => (histCandidates g.2).flatMap fun h =>
      (shapeWords gs).map ((g.1,h)::·)

def shapeBudget : Shape → Nat
  | [] => 1
  | g::gs => (g.2+1)*(g.2+1)*shapeBudget gs

theorem shape_words_length (s : Shape) : (shapeWords s).length=shapeBudget s := by
  induction s with
  | nil => rfl
  | cons g gs ih =>
    simp [shapeWords,shapeBudget,List.length_flatMap,ih,sum_const,hist_candidates_length]

theorem unblocked_hist {gs : Groups} (h : groupBlocked gs=false) :
    ∀ g∈gs, g.2.empty=0 := by
  intro g hg
  cases e : g.2.empty with
  | zero => rfl
  | succ n =>
    have yes : groupBlocked gs=true := List.any_eq_true.mpr ⟨g,hg,by simp [e]⟩
    rw [h] at yes
    contradiction

theorem shape_words_mem (gs : Groups) (h : groupBlocked gs=false) :
    gs∈shapeWords (shape gs) := by
  induction gs with
  | nil => simp [shapeWords,shape]
  | cons g gs ih =>
    have a := unblocked_hist h g (by simp)
    have t : groupBlocked gs=false := by
      change (decide (g.2.empty>0) || groupBlocked gs)=false at h
      rw [a] at h
      simpa using h
    change g::gs∈(histCandidates g.2.size).flatMap (fun h => (shapeWords (shape gs)).map ((g.1,h)::·))
    exact List.mem_flatMap.mpr ⟨g.2,hist_candidates_mem _ a,List.mem_map.mpr ⟨gs,ih t,rfl⟩⟩

def GUnique (fs : GroupFrontier) : Prop := fs.Pairwise (fun a b => a.1≠b.1)

theorem g_add_unique {fs : GroupFrontier} (h : GUnique fs) (e : GroupEntry) :
    GUnique (gAdd e fs) := by
  induction fs with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    unfold gAdd
    split
    next same => exact List.pairwise_cons.mpr ⟨head,tail⟩
    next diff =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro b hb
      rcases g_add_key hb with eq | ⟨c,hc,eq⟩
      · exact fun ne => diff (ne.trans eq)
      · exact fun ne => head c hc (ne.trans eq)

theorem g_consolidate_unique (fs : GroupFrontier) : GUnique (gConsolidate fs) := by
  induction fs with
  | nil => exact List.Pairwise.nil
  | cons e es ih => exact g_add_unique ih e

theorem g_compact_unique (fs : GroupFrontier) : GUnique (gCompact fs) :=
  List.Pairwise.filter gLive (g_consolidate_unique fs)

theorem g_compact_live {e : GroupEntry} {fs : GroupFrontier} (h : e∈gCompact fs) :
    groupBlocked e.1=false := by
  have h := (List.mem_filter.mp h).2
  simpa [gLive,Bool.and_eq_true] using (Bool.and_eq_true_iff.mp h).2

theorem group_key_bound {s : Shape} {fs : GroupFrontier}
    (h : HasShape s fs) (u : GUnique fs) (live : ∀ e∈fs,groupBlocked e.1=false) :
    fs.length≤shapeBudget s := by
  have nd : (fs.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact u
  have sub : fs.map Prod.fst ⊆ shapeWords s := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have b := shape_words_mem e.1 (live e he)
    rwa [h e he] at b
  simpa [shape_words_length] using nd.length_le_of_subset sub

theorem g_stage_bound (rs : List Row) (k : Nat) :
    (gStage rs k).length≤shapeBudget (stageShape rs k) := by
  apply group_key_bound (g_stage_shape rs k)
  · cases k <;> exact g_compact_unique _
  · intro e he
    cases k <;> exact g_compact_live he

def shapeSize (s : Shape) : Nat := (s.map Prod.snd).sum

theorem shape_budget_poly (s : Shape) (n : Nat) (h : ∀ a∈s,a.2≤n) :
    shapeBudget s≤(n+1)^(2*s.length) := by
  induction s with
  | nil => simp [shapeBudget]
  | cons a as ih =>
    have b := Nat.add_le_add_right (h a (by simp)) 1
    have t := ih (fun g hg => h g (by simp [hg]))
    calc
      _ ≤ (n+1)*(n+1)*(n+1)^(2*as.length) :=
        Nat.mul_le_mul (Nat.mul_le_mul b b) t
      _ = (n+1)^(2*(a::as).length) := by
        rw [←Nat.pow_two,←Nat.pow_add]
        congr 1
        simp
        omega

theorem shape_member_size {s : Shape} {a : Row × Nat} (h : a∈s) :
    a.2≤shapeSize s := by
  induction s with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [shapeSize]
    · have t := ih h
      simp only [shapeSize,List.map_cons,List.sum_cons] at *
      omega

theorem g_stage_poly_keys (rs : List Row) (k : Nat) :
    (gStage rs k).length≤(shapeSize (stageShape rs k)+1)^(2*(stageShape rs k).length) :=
  Nat.le_trans (g_stage_bound rs k) (shape_budget_poly _ _ (fun _ h => shape_member_size h))

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def DistinctRows (gs : Groups) : Prop := gs.Pairwise (fun a b => a.1≠b.1)

theorem add_group_unique {gs : Groups} (h : DistinctRows gs) (g : Group) :
    DistinctRows (addGroup g gs) := by
  induction gs with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    unfold addGroup
    split
    next same => exact List.pairwise_cons.mpr ⟨head,tail⟩
    next diff =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro b hb
      rcases add_group_key hb with eq | ⟨c,hc,eq⟩
      · exact fun ne => diff (ne.trans eq)
      · exact fun ne => head c hc (ne.trans eq)

theorem merge_group_unique (gs : Groups) : DistinctRows (mergeGroups gs) := by
  induction gs with
  | nil => exact List.Pairwise.nil
  | cons g gs ih => exact add_group_unique ih g

theorem shape_distinct {gs : Groups} (h : DistinctRows gs) :
    (shape gs).Pairwise (fun a b => a.1≠b.1) := by
  rw [shape,List.pairwise_map]
  exact h

theorem shape_add_size (a : Row × Nat) (s : Shape) :
    shapeSize (shapeAdd a s)=a.2+shapeSize s := by
  induction s with
  | nil => simp [shapeAdd,shapeSize]
  | cons b bs ih =>
    unfold shapeAdd
    split
    · simp [shapeSize]; omega
    · change b.2+shapeSize (shapeAdd a bs)=_
      rw [ih]
      change b.2+(a.2+shapeSize bs)=a.2+(b.2+shapeSize bs)
      omega

theorem shape_merge_size (s : Shape) : shapeSize (shapeMerge s)=shapeSize s := by
  induction s with
  | nil => rfl
  | cons a as ih => rw [shapeMerge,shape_add_size,ih]; rfl

theorem shape_step_size (s : Shape) : shapeSize (shapeStep s)=shapeSize s := by
  rw [shapeStep,shape_merge_size]
  simp [shapeSize,List.map_map,Function.comp_def]

theorem shape_project_size (s : Shape) : shapeSize (shapeProject s)≤shapeSize s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    cases h : inactive a.1 <;> simp [shapeProject,shapeSize,h] at * <;> omega

theorem hist_single_size (d : Domain) : (Histogram.single d).size=1 := by
  obtain ⟨x,y⟩ := d
  cases x <;> cases y <;> rfl

theorem raw_shape_size (rs : List Row) (ds : List Domain) (h : ds.length=rs.length) :
    shapeSize (shape (List.zipWith (fun r d => (r,Histogram.single d)) rs ds))=rs.length := by
  induction rs generalizing ds with
  | nil => rfl
  | cons r rs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      change (Histogram.single d).size+shapeSize
        (shape (List.zipWith (fun r d => (r,Histogram.single d)) rs ds))=_
      rw [hist_single_size,ih ds (by simpa using h),List.length_cons]
      omega

theorem group_rows_size (rs : List Row) :
    shapeSize (shape (groupRows rs (fullDomains rs)))=rs.length := by
  rw [groupRows,shape_merge,shape_merge_size,raw_shape_size]
  simp [fullDomains]

theorem stage_shape_size (rs : List Row) (k : Nat) :
    shapeSize (stageShape rs k)≤rs.length := by
  induction k with
  | zero =>
    have b := shape_project_size (shape (groupRows rs (fullDomains rs)))
    rw [group_rows_size] at b
    exact b
  | succ k ih =>
    have b := shape_project_size (shapeStep (stageShape rs k))
    rw [shape_step_size] at b
    exact Nat.le_trans b ih

theorem g_stage_input_bound (rs : List Row) (k : Nat) :
    (gStage rs k).length≤(rs.length+1)^(2*(stageShape rs k).length) := by
  apply Nat.le_trans (g_stage_poly_keys rs k)
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (stage_shape_size rs k) 1) _

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

theorem shape_representative (s : Shape) :
    shape (s.map (fun a => (a.1,(⟨0,0,0,a.2⟩ : Histogram))))=s := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    change (a.1,(⟨0,0,0,a.2⟩ : Histogram).size)::
      shape (as.map (fun a => (a.1,(⟨0,0,0,a.2⟩ : Histogram))))=a::as
    rw [ih]
    simp [Histogram.size]

theorem shape_step_unique (s : Shape) :
    (shapeStep s).Pairwise (fun a b => a.1≠b.1) := by
  let gs : Groups := s.map (fun a => (a.1,⟨0,0,0,a.2⟩))
  have e : shape gs=s := shape_representative s
  have h := shape_distinct (merge_group_unique (gs.map (stepGroup false)))
  change (shape (groupStep false gs)).Pairwise (fun a b => a.1≠b.1) at h
  rw [shape_step,e] at h
  exact h

theorem stage_shape_unique (rs : List Row) (k : Nat) :
    (stageShape rs k).Pairwise (fun a b => a.1≠b.1) := by
  cases k
  · exact List.Pairwise.filter _ (shape_distinct (merge_group_unique _))
  · exact List.Pairwise.filter _ (shape_step_unique _)

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
