import PvsNP.SignedGroupStep

/-! Coefficient consolidation after dynamic suffix-row grouping. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

abbrev GroupEntry := Groups × Int
abbrev GroupFrontier := List GroupEntry

def gLinear (f : Groups → Int) : GroupFrontier → Int
  | [] => 0
  | e::es => e.2*f e.1+gLinear f es

def gAdd (e : GroupEntry) : GroupFrontier → GroupFrontier
  | [] => [e]
  | a::as => if a.1=e.1 then (a.1,a.2+e.2)::as else a::gAdd e as

def gConsolidate : GroupFrontier → GroupFrontier
  | [] => []
  | e::es => gAdd e (gConsolidate es)

def gLive (e : GroupEntry) : Bool := e.2!=0 && !(groupBlocked e.1)

def gCompact (fs : GroupFrontier) : GroupFrontier :=
  (gConsolidate fs).filter gLive

theorem g_add_linear (f : Groups → Int) (e : GroupEntry) (fs : GroupFrontier) :
    gLinear f (gAdd e fs)=e.2*f e.1+gLinear f fs := by
  induction fs with
  | nil => simp [gAdd,gLinear]
  | cons a as ih =>
    unfold gAdd
    split
    next h => simp only [gLinear,Int.add_mul,h]; omega
    next h => simp only [gLinear,ih]; omega

theorem g_consolidate_linear (f : Groups → Int) (fs : GroupFrontier) :
    gLinear f (gConsolidate fs)=gLinear f fs := by
  induction fs with
  | nil => rfl
  | cons e es ih => rw [gConsolidate,g_add_linear,gLinear,ih]

theorem g_filter_linear (m : Nat) (fs : GroupFrontier) :
    gLinear (groupSigned m) (fs.filter gLive)=gLinear (groupSigned m) fs := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    cases h : gLive e
    · have z : e.2*groupSigned m e.1=0 := by
        by_cases ne : e.2=0
        · simp [ne]
        · have b : groupBlocked e.1=true := by
            cases t : groupBlocked e.1 <;> simp_all [gLive]
          rw [group_signed_blocked m b,Int.mul_zero]
      simp [h,gLinear,ih,z]
    · simp [h,gLinear,ih]

theorem g_compact_exact (m : Nat) (fs : GroupFrontier) :
    gLinear (groupSigned m) (gCompact fs)=gLinear (groupSigned m) fs := by
  rw [gCompact,g_filter_linear,g_consolidate_linear]

theorem g_add_key {a e : GroupEntry} {fs : GroupFrontier} (h : a∈gAdd e fs) :
    a.1=e.1 ∨ ∃ b∈fs,a.1=b.1 := by
  induction fs with
  | nil =>
    simp [gAdd] at h
    exact Or.inl (congrArg Prod.fst h)
  | cons b bs ih =>
    unfold gAdd at h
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

theorem g_consolidate_key {a : GroupEntry} {fs : GroupFrontier} (h : a∈gConsolidate fs) :
    ∃ b∈fs,a.1=b.1 := by
  induction fs generalizing a with
  | nil => contradiction
  | cons e es ih =>
    rcases g_add_key h with eq | ⟨b,hb,eq⟩
    · exact ⟨e,by simp,eq⟩
    · obtain ⟨c,hc,ec⟩ := ih hb
      exact ⟨c,by simp [hc],eq.trans ec⟩

theorem g_compact_key {a : GroupEntry} {fs : GroupFrontier} (h : a∈gCompact fs) :
    ∃ b∈fs,a.1=b.1 := g_consolidate_key (List.mem_filter.mp h).1

def GAligned (m : Nat) (fs : GroupFrontier) : Prop :=
  ∀ e∈fs, GroupRect m e.1

def gRawStep (fs : GroupFrontier) : GroupFrontier :=
  fs.flatMap fun e => [(groupStep false e.1,e.2),(groupStep true e.1,-e.2)]

def gAdvance (fs : GroupFrontier) : GroupFrontier := gCompact (gRawStep fs)

theorem g_raw_aligned {m : Nat} {fs : GroupFrontier} (h : GAligned (m+1) fs) :
    GAligned m (gRawStep fs) := by
  intro e he
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact group_step_rect (h a ha) false
  · exact group_step_rect (h a ha) true

theorem g_advance_aligned {m : Nat} {fs : GroupFrontier} (h : GAligned (m+1) fs) :
    GAligned m (gAdvance fs) := by
  intro e he
  obtain ⟨a,ha,eq⟩ := g_compact_key he
  rw [eq]
  exact g_raw_aligned h a ha

theorem g_raw_exact {m : Nat} {fs : GroupFrontier} (h : GAligned (m+1) fs) :
    gLinear (groupSigned m) (gRawStep fs)=gLinear (groupSigned (m+1)) fs := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    change e.2*groupSigned m (groupStep false e.1)+
      (-e.2*groupSigned m (groupStep true e.1)+gLinear (groupSigned m) (gRawStep es))=_
    rw [ht,gLinear,group_signed_step (h e (by simp)),Int.mul_sub,Int.neg_mul]
    omega

theorem g_advance_exact {m : Nat} {fs : GroupFrontier} (h : GAligned (m+1) fs) :
    gLinear (groupSigned m) (gAdvance fs)=gLinear (groupSigned (m+1)) fs := by
  rw [gAdvance,g_compact_exact]
  exact g_raw_exact h

def gRun : Nat → GroupFrontier → Int
  | 0,fs => gLinear groupWeight fs
  | m+1,fs => gRun m (gAdvance fs)

theorem g_zero_exact {fs : GroupFrontier} (h : GAligned 0 fs) :
    gLinear groupWeight fs=gLinear (groupSigned 0) fs := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    simp only [gLinear,ih (fun a ha => h a (by simp [ha])),group_signed_zero (h e (by simp))]

theorem g_run_exact {m : Nat} {fs : GroupFrontier} (h : GAligned m fs) :
    gRun m fs=gLinear (groupSigned m) fs := by
  induction m generalizing fs with
  | zero => exact g_zero_exact h
  | succ m ih => rw [gRun,ih (g_advance_aligned h),g_advance_exact h]

def gInitial (rs : List Row) : GroupFrontier := [(groupRows rs (fullDomains rs),1)]

theorem g_initial_aligned {m : Nat} {rs : List Row} (h : Rectangular m rs) :
    GAligned m (gInitial rs) := by
  intro e he
  simp [gInitial] at he
  subst e
  exact group_rows_rect h _

def groupCount (m : Nat) (rs : List Row) : Int := gRun m (gInitial rs)

theorem group_count_exact {m : Nat} {rs : List Row} (h : Rectangular m rs) :
    groupCount m rs=fastCount m rs := by
  rw [groupCount,g_run_exact (g_initial_aligned h)]
  simp only [gInitial,gLinear,Int.one_mul,Int.add_zero,group_signed_rows]
  exact (fast_exact h (by simp [fullDomains])).symm

theorem group_count_cnf (f : Formula) :
    0<groupCount f.length (compile f (canonicalOrder f)) ↔ Satisfiable f := by
  rw [group_count_exact (compile_rectangular f _)]
  exact fastCount_cnf f

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
