import PvsNP.SmallModuli

/-! Reduce each scalar arithmetic operation rather than first forming
an unbounded integer and reducing only after a whole frontier stage.
The domain keys and histogram updates are independent of coefficients. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
open BooleanPolynomial (Congruent congr_add congr_mul residueProduct residueProduct_exact)

def modAdd (p : Int) (e : GroupEntry) : GroupFrontier → GroupFrontier
  | [] => [(e.1,e.2%p)]
  | a::as => if a.1=e.1 then (a.1,(a.2+e.2)%p)::as else a::modAdd p e as

def modConsolidate (p : Int) : GroupFrontier → GroupFrontier
  | [] => []
  | e::es => modAdd p e (modConsolidate p es)

theorem mod_add_linear (p : Int) (f : Groups → Int) (e : GroupEntry) (fs : GroupFrontier) :
    Congruent p (gLinear f (modAdd p e fs)) (e.2*f e.1+gLinear f fs) := by
  induction fs with
  | nil =>
    simp only [modAdd,gLinear,Int.add_zero]
    exact congr_mul (Int.emod_emod _ _) (show Congruent p (f e.1) (f e.1) from rfl)
  | cons a as ih =>
    unfold modAdd
    split
    next eq =>
      simp only [gLinear]
      have c : Congruent p ((a.2+e.2)%p*f a.1) ((a.2+e.2)*f a.1) :=
        congr_mul (Int.emod_emod _ _) (show Congruent p (f a.1) (f a.1) from rfl)
      have d := congr_add c (show Congruent p (gLinear f as) (gLinear f as) from rfl)
      rw [Int.add_mul,eq] at d
      have z : a.2*f e.1+e.2*f e.1+gLinear f as=e.2*f e.1+(a.2*f e.1+gLinear f as) := by omega
      rw [z] at d
      simpa only [eq] using d
    next ne =>
      simp only [gLinear]
      have c := congr_add (show Congruent p (a.2*f a.1) (a.2*f a.1) from rfl) ih
      have z : a.2*f a.1+(e.2*f e.1+gLinear f as)=e.2*f e.1+(a.2*f a.1+gLinear f as) := by omega
      rw [z] at c
      exact c

theorem mod_consolidate_linear (p : Int) (f : Groups → Int) (fs : GroupFrontier) :
    Congruent p (gLinear f (modConsolidate p fs)) (gLinear f fs) := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    exact (mod_add_linear p f e (modConsolidate p es)).trans
      (congr_add (show Congruent p (e.2*f e.1) (e.2*f e.1) from rfl) ih)

def modCompact (p : Int) (fs : GroupFrontier) : GroupFrontier :=
  (modConsolidate p fs).filter gLive

theorem mod_compact_exact (p : Int) (m : Nat) (fs : GroupFrontier) :
    Congruent p (gLinear (groupSigned m) (modCompact p fs)) (gLinear (groupSigned m) fs) := by
  rw [modCompact,g_filter_linear]
  exact mod_consolidate_linear p _ fs

theorem mod_add_key {p : Int} {e a : GroupEntry} {fs : GroupFrontier}
    (h : a∈modAdd p e fs) : a.1=e.1 ∨ ∃ b∈fs,a.1=b.1 := by
  induction fs with
  | nil =>
    simp [modAdd] at h
    have z := congrArg (fun x : GroupEntry => x.1) h
    exact Or.inl z
  | cons b bs ih =>
    unfold modAdd at h
    split at h
    next eq =>
      rcases List.mem_cons.mp h with e | hm
      · exact Or.inl ((congrArg Prod.fst e).trans eq)
      · exact Or.inr ⟨a,by simp [hm],rfl⟩
    next ne =>
      rcases List.mem_cons.mp h with e | hm
      · exact Or.inr ⟨b,by simp,congrArg Prod.fst e⟩
      · rcases ih hm with e | ⟨c,hc,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨c,by simp [hc],e⟩

theorem mod_consolidate_key {p : Int} {a : GroupEntry} {fs : GroupFrontier}
    (h : a∈modConsolidate p fs) : ∃ b∈fs,a.1=b.1 := by
  induction fs generalizing a with
  | nil => contradiction
  | cons e es ih =>
    rcases mod_add_key h with eq | ⟨b,hb,eq⟩
    · exact ⟨e,by simp,eq⟩
    · obtain ⟨c,hc,ec⟩ := ih hb
      exact ⟨c,by simp [hc],eq.trans ec⟩

theorem mod_compact_key {p : Int} {a : GroupEntry} {fs : GroupFrontier}
    (h : a∈modCompact p fs) : ∃ b∈fs,a.1=b.1 :=
  mod_consolidate_key (List.mem_filter.mp h).1

theorem mod_compact_aligned {p : Int} {m : Nat} {fs : GroupFrontier}
    (h : GAligned m fs) : GAligned m (modCompact p fs) := by
  intro e he
  obtain ⟨a,ha,eq⟩ := mod_compact_key he
  rw [eq]
  exact h a ha

def modHistogram (p : Int) (h : Histogram) : Int :=
  if h.empty=0 then residueProduct p (List.replicate h.both 2) else 0

theorem mod_histogram_exact (p : Int) (h : Histogram) :
    modHistogram p h=h.value 1 1%p := by
  unfold modHistogram Histogram.value
  cases e : h.empty with
  | zero => simp [residueProduct_exact,Int.one_pow]
  | succ k => simp [Int.pow_succ,Int.one_pow]

def modGroupWeight (p : Int) (gs : Groups) : Int :=
  residueProduct p (gs.map (fun g => modHistogram p g.2))

theorem mod_group_weight_exact (p : Int) (gs : Groups) :
    modGroupWeight p gs=groupWeight gs%p := by
  rw [modGroupWeight,residueProduct_exact]
  unfold groupWeight
  have e : ∀ g : Group, Congruent p (modHistogram p g.2) (g.2.value 1 1) := by
    intro g
    unfold Congruent
    rw [mod_histogram_exact,Int.emod_emod]
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,List.prod_cons]
    exact congr_mul (e g) ih

def modProjectEntry (p : Int) (e : GroupEntry) : GroupEntry :=
  (liveGroups e.1,(e.2*modGroupWeight p (e.1.filter (fun g => inactive g.1)))%p)

theorem mod_project_entry_linear (p : Int) (m : Nat) (fs : GroupFrontier) :
    Congruent p (gLinear (groupSigned m) (fs.map (modProjectEntry p)))
      (gLinear (groupSigned m) (fs.map gProjectEntry)) := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,gLinear,modProjectEntry,gProjectEntry]
    apply congr_add _ ih
    apply congr_mul _ (show Congruent p (groupSigned m (liveGroups e.1)) (groupSigned m (liveGroups e.1)) from rfl)
    unfold Congruent
    rw [Int.emod_emod,mod_group_weight_exact]
    unfold groupWeight expiredWeight
    rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod]

def modProject (p : Int) (fs : GroupFrontier) : GroupFrontier :=
  modCompact p (fs.map (modProjectEntry p))

theorem mod_project_aligned {p : Int} {m : Nat} {fs : GroupFrontier} (h : GAligned m fs) :
    GAligned m (modProject p fs) := by
  apply mod_compact_aligned
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  intro g hg
  exact h a ha g (List.mem_filter.mp hg).1

theorem mod_project_exact (p : Int) {m : Nat} {fs : GroupFrontier} (h : GAligned m fs) :
    Congruent p (gLinear (groupSigned m) (modProject p fs)) (gLinear (groupSigned m) fs) := by
  have e := (mod_compact_exact p m (fs.map (modProjectEntry p))).trans (mod_project_entry_linear p m fs)
  have z := g_project_exact h
  rw [gProject,g_compact_exact] at z
  rw [z] at e
  exact e

def modAdvance (p : Int) (fs : GroupFrontier) : GroupFrontier :=
  modCompact p (gRawStep fs)

theorem mod_advance_aligned {p : Int} {m : Nat} {fs : GroupFrontier} (h : GAligned (m+1) fs) :
    GAligned m (modAdvance p fs) := mod_compact_aligned (g_raw_aligned h)

theorem mod_advance_exact (p : Int) {m : Nat} {fs : GroupFrontier} (h : GAligned (m+1) fs) :
    Congruent p (gLinear (groupSigned m) (modAdvance p fs)) (gLinear (groupSigned (m+1)) fs) := by
  have e := mod_compact_exact p m (gRawStep fs)
  rw [g_raw_exact h] at e
  exact e

def modFinal (p : Int) : GroupFrontier → Int
  | [] => 0
  | e::es => ((e.2*modGroupWeight p e.1)%p+modFinal p es)%p

theorem mod_final_exact (p : Int) (fs : GroupFrontier) :
    modFinal p fs=gLinear groupWeight fs%p := by
  induction fs with
  | nil => simp [modFinal,gLinear]
  | cons e es ih =>
    simp only [modFinal,gLinear,ih,mod_group_weight_exact]
    rw [Int.mul_emod e.2 (groupWeight e.1%p),Int.emod_emod,←Int.mul_emod,←Int.add_emod]

def modRun (p : Int) : Nat → GroupFrontier → Int
  | 0,fs => modFinal p fs
  | k+1,fs => modRun p k (modProject p (modAdvance p fs))

theorem mod_run_exact (p : Int) {m : Nat} {fs : GroupFrontier} (h : GAligned m fs) :
    modRun p m fs=gLinear (groupSigned m) fs%p := by
  induction m generalizing fs with
  | zero => rw [modRun,mod_final_exact,g_zero_exact h]
  | succ m ih =>
    have a := mod_advance_aligned (p := p) h
    rw [modRun,ih (mod_project_aligned a)]
    exact (mod_project_exact p a).trans (mod_advance_exact p h)

def boundedModCount (p : Int) (m : Nat) (rs : List Row) : Int :=
  modRun p m (modProject p (gInitial rs))

theorem bounded_mod_count_exact (p : Int) {m : Nat} {rs : List Row} (h : Rectangular m rs) :
    boundedModCount p m rs=groupedModCount p m rs := by
  rw [boundedModCount,mod_run_exact p (mod_project_aligned (g_initial_aligned h)),
    groupedModCount,g_mod_run_exact p (g_reduce_aligned (g_project_aligned (g_initial_aligned h)))]
  have e := g_reduce_exact p m (gProject (gInitial rs))
  rw [g_project_exact (g_initial_aligned h)] at e
  exact (mod_project_exact p (g_initial_aligned h)).trans e.symm

def ModRange (p : Int) (fs : GroupFrontier) : Prop :=
  ∀ e∈fs,0≤e.2 ∧ e.2<p

theorem mod_add_range {p : Int} (hp : 0<p) (e : GroupEntry) {fs : GroupFrontier}
    (h : ModRange p fs) : ModRange p (modAdd p e fs) := by
  induction fs with
  | nil =>
    intro a ha
    simp [modAdd] at ha
    subst a
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩
  | cons a as ih =>
    have ht : ModRange p as := fun b hb => h b (by simp [hb])
    intro b hb
    unfold modAdd at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩
      · exact ht b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact h b (by simp)
      · exact ih ht b hb

theorem mod_consolidate_range {p : Int} (hp : 0<p) (fs : GroupFrontier) :
    ModRange p (modConsolidate p fs) := by
  induction fs with
  | nil => intro e he; contradiction
  | cons e es ih => exact mod_add_range hp e ih

theorem mod_compact_range {p : Int} (hp : 0<p) (fs : GroupFrontier) :
    ModRange p (modCompact p fs) :=
  fun e he => mod_consolidate_range hp fs e (List.mem_filter.mp he).1

theorem mod_add_unique {p : Int} {fs : GroupFrontier} (h : GUnique fs) (e : GroupEntry) :
    GUnique (modAdd p e fs) := by
  induction fs with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    unfold modAdd
    split
    next same => exact List.pairwise_cons.mpr ⟨head,tail⟩
    next diff =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro b hb
      rcases mod_add_key hb with eq | ⟨c,hc,eq⟩
      · exact fun ne => diff (ne.trans eq)
      · exact fun ne => head c hc (ne.trans eq)

theorem mod_consolidate_unique (p : Int) (fs : GroupFrontier) : GUnique (modConsolidate p fs) := by
  induction fs with
  | nil => exact List.Pairwise.nil
  | cons e es ih => exact mod_add_unique ih e

theorem mod_compact_unique (p : Int) (fs : GroupFrontier) : GUnique (modCompact p fs) :=
  List.Pairwise.filter gLive (mod_consolidate_unique p fs)

theorem mod_compact_shape {p : Int} {s : Shape} {fs : GroupFrontier} (h : HasShape s fs) :
    HasShape s (modCompact p fs) := by
  intro e he
  obtain ⟨a,ha,eqa⟩ := mod_compact_key he
  rw [eqa]
  exact h a ha

theorem mod_advance_shape {p : Int} {s : Shape} {fs : GroupFrontier} (h : HasShape s fs) :
    HasShape (shapeStep s) (modAdvance p fs) := by
  apply mod_compact_shape
  intro e he
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · rw [shape_step,h b hb]
  · rw [shape_step,h b hb]

theorem mod_project_shape {p : Int} {s : Shape} {fs : GroupFrontier} (h : HasShape s fs) :
    HasShape (shapeProject s) (modProject p fs) := by
  apply mod_compact_shape
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  change shape (liveGroups a.1)=_
  rw [←h a ha,shape_project]

def boundedModStage (p : Int) (rs : List Row) : Nat → GroupFrontier
  | 0 => modProject p (gInitial rs)
  | k+1 => modProject p (modAdvance p (boundedModStage p rs k))

theorem bounded_mod_stage_shape (p : Int) (rs : List Row) (k : Nat) :
    HasShape (stageShape rs k) (boundedModStage p rs k) := by
  induction k with
  | zero =>
    apply mod_project_shape
    intro e he
    simp [gInitial] at he
    subst e
    rfl
  | succ k ih => exact mod_project_shape (mod_advance_shape ih)

theorem bounded_mod_stage_range {p : Int} (hp : 0<p) (rs : List Row) (k : Nat) :
    ModRange p (boundedModStage p rs k) := by
  cases k <;> exact mod_compact_range hp _

theorem bounded_mod_stage_unique (p : Int) (rs : List Row) (k : Nat) :
    GUnique (boundedModStage p rs k) := by
  cases k <;> exact mod_compact_unique p _

theorem bounded_mod_stage_live {p : Int} {rs : List Row} {k : Nat} {e : GroupEntry}
    (h : e∈boundedModStage p rs k) : groupBlocked e.1=false := by
  cases k <;>
    have h := (List.mem_filter.mp h).2
    <;> simpa [gLive,Bool.and_eq_true] using (Bool.and_eq_true_iff.mp h).2

theorem bounded_mod_stage_keys (p : Int) (rs : List Row) (k : Nat) :
    (boundedModStage p rs k).length≤shapeBudget (stageShape rs k) :=
  group_key_bound (bounded_mod_stage_shape p rs k) (bounded_mod_stage_unique p rs k)
    (fun _ he => bounded_mod_stage_live he)

open BooleanPolynomial (Bounded)
open BooleanPolynomial.ModulusCover (smallModulus smallGroupedSAT small_grouped_sat_correct)

def boundedModSAT (n : Nat) (f : Formula) : Bool :=
  let rs := compile f (List.range n)
  (List.range (n+1)).any (fun i => boundedModCount (smallModulus n i) f.length rs != 0)

theorem bounded_mod_sat_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    boundedModSAT n f=true ↔ Satisfiable f := by
  unfold boundedModSAT
  simp only [bounded_mod_count_exact _ (compile_rectangular f _)]
  exact small_grouped_sat_correct h

theorem bounded_mod_sat_all (f : Formula) :
    boundedModSAT (formulaCode f).length f=true ↔ Satisfiable f :=
  bounded_mod_sat_correct (fun _ hc _ hl => lit_lt_formula hc hl)

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
