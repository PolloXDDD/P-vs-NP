import PvsNP.ResolutionWidthTransport

/-! A binary splitting proof of local entailment with a sharper
explicit step bound. This constructs real resolution references by
subsumption transport, using no semantic inference or weakening rule. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (has strip resolve holds override)
open BooleanPolynomial.Calculus.Closure (clauseWidth boundedWidth scope_member)

def Falsifiable (c : Clause) : Prop := ∃ a : Nat→Bool,∀ l∈c,a l.index≠l.positive

theorem split_target_falsifiable {c : Clause} {x : Nat} (h : Falsifiable c)
    (no : ∀ l∈c,l.index≠x) (b : Bool) : Falsifiable (⟨x,b⟩::c) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨override a x (!b),?_⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl|old
  · cases b <;> simp [override]
  · simpa [override,no l old] using ha l old

theorem split_regular {c : Clause} {x : Nat} (no : ∀ l∈c,l.index≠x) :
    valid x (⟨x,true⟩::c) (⟨x,false⟩::c)=true := by
  apply (valid_iff _ _ _).mpr
  have yes (b : Bool) : has x b (⟨x,b⟩::c)=true :=
    (VariableElimination.has_exact _ _ _).mpr ⟨⟨x,b⟩,by simp,rfl,rfl⟩
  have absent (b : Bool) : has x (!b) (⟨x,b⟩::c)=false := by
    apply (VariableElimination.has_false _ _ _).mpr
    rintro ⟨l,hl,e,s⟩
    rcases List.mem_cons.mp hl with rfl|old
    · cases b <;> contradiction
    · exact no l old e
  exact ⟨yes true,absent true,yes false,absent false⟩

theorem split_resolvent_sub {c : Clause} {x : Nat} :
    Subclause (resolve x (⟨x,true⟩::c) (⟨x,false⟩::c)) c := by
  intro l hl
  simp [resolve,strip] at hl
  exact hl.1

theorem false_sign_unique (a b c : Bool) (hb : a≠b) (hc : a≠c) : b=c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem leaf_subclause {f : Formula} {target : Clause}
    (supported : ∀ c∈f,∀ l∈c,∃ u∈target,u.index=l.index)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (fal : Falsifiable target) :
    ∃ c∈f,Subclause c target := by
  obtain ⟨a,ha⟩ := fal
  have fail : ¬Residual.satisfies a f := by
    intro sat
    obtain ⟨l,hl,yes⟩ := entails a sat
    exact ha l hl yes
  have wit : ∃ c∈f,¬holds a c := by
    apply Classical.byContradiction
    intro no
    exact fail (fun c hc => Classical.byContradiction (fun bad => no ⟨c,hc,bad⟩))
  obtain ⟨c,hc,bad⟩ := wit
  refine ⟨c,hc,?_⟩
  intro l hl
  obtain ⟨u,hu,e⟩ := supported c hc l hl
  have lf : a l.index≠l.positive := fun eq => bad ⟨l,hl,eq⟩
  have uf : a l.index≠u.positive := by rw [←e]; exact ha u hu
  have s := false_sign_unique _ _ _ lf uf
  have same : l=u := by cases l; cases u; simp_all
  exact same.symm ▸ hu

/-- Splitting t remaining distinct variables needs at most 2^t-1
new numbered steps, and all new clauses fit the fixed allowed
variable set. Ambient unrelated rows obey their own width cap.
Subclauses of the premises suffice; no assumptions are added. -/
theorem local_split_trace {W : Nat} {f db : Formula} {target : Clause}
    {todo vars : List Nat}
    (covered : Covered f db) (prior : boundedWidth W db)
    (size : vars.length≤W) (targetVars : ∀ l∈target,l.index∈vars)
    (todoVars : todo⊆vars) (distinct : todo.Nodup)
    (disjoint : ∀ x∈todo,∀ l∈target,l.index≠x)
    (supported : ∀ c∈f,∀ l∈c,l.index∈todo ∨ ∃ u∈target,u.index=l.index)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (fal : Falsifiable target) :
    ∃ ss out,run db ss=some out ∧ Covered [target] out ∧
      ss.length+1≤2^todo.length ∧ boundedWidth W out := by
  induction todo generalizing db target with
  | nil =>
    have h : ∀ c∈f,∀ l∈c,∃ u∈target,u.index=l.index := by
      intro c hc l hl
      simpa using supported c hc l hl
    obtain ⟨c,hc,sub⟩ := leaf_subclause h entails fal
    obtain ⟨p,hp,ps⟩ := covered c hc
    exact ⟨[],db,rfl,singleton_weaken (singleton_covered hp) (subclause_trans ps sub),by simp,prior⟩
  | cons x xs ih =>
    have no : ∀ l∈target,l.index≠x := disjoint x (by simp)
    have nd := List.nodup_cons.mp distinct
    have inc : xs⊆vars := fun y hy => todoVars (by simp [hy])
    have headVar : x∈vars := todoVars (by simp)
    have tv (b : Bool) : ∀ l∈⟨x,b⟩::target,l.index∈vars := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl|old
      · exact headVar
      · exact targetVars l old
    have dj (b : Bool) : ∀ y∈xs,∀ l∈⟨x,b⟩::target,l.index≠y := by
      intro y hy l hl
      rcases List.mem_cons.mp hl with rfl|old
      · intro e
        change x=y at e
        exact nd.1 (e.symm ▸ hy)
      · exact disjoint y (by simp [hy]) l old
    have sup (b : Bool) : ∀ c∈f,∀ l∈c,
        l.index∈xs ∨ ∃ u∈⟨x,b⟩::target,u.index=l.index := by
      intro c hc l hl
      rcases supported c hc l hl with h|⟨u,hu,e⟩
      · rcases List.mem_cons.mp h with e|m
        · exact .inr ⟨⟨x,b⟩,by simp,e.symm⟩
        · exact .inl m
      · exact .inr ⟨u,by simp [hu],e⟩
    have ent (b : Bool) : ∀ a : Nat→Bool,Residual.satisfies a f → holds a (⟨x,b⟩::target) := by
      intro a h
      obtain ⟨l,hl,e⟩ := entails a h
      exact ⟨l,by simp [hl],e⟩
    obtain ⟨ps,u,pu,pos,pl,uw⟩ := ih covered prior (tv true) inc nd.2 (dj true)
      (sup true) (ent true) (split_target_falsifiable fal no true)
    obtain ⟨ns,v,nv,neg,nl,vw⟩ := ih (covered_mono covered (run_subset pu)) uw (tv false)
      inc nd.2 (dj false) (sup false) (ent false) (split_target_falsifiable fal no false)
    obtain ⟨ts,out,ok,len,final,ow⟩ := resolution_into_width
      (covered_mono pos (run_subset nv)) neg (split_regular no) split_resolvent_sub vw
      (Nat.le_trans (width_from_indices targetVars) size)
    refine ⟨ps++ns++ts,out,?_,final,?_,ow⟩
    · rw [run_append,run_append,pu]
      simp [nv,ok]
    · simp only [List.length_append,List.length_cons,Nat.pow_succ]
      omega

/-- Direct local consequence using only the variables of the finite
local alphabet. The bound is independent of premise count and
does not add a unit assignment to the proof database. -/
theorem local_split_consequence {k W : Nat} {f db : Formula} {target : Clause}
    (bd : BooleanPolynomial.Bounded k f) (tb : ∀ l∈target,l.index<k)
    (covered : Covered f db) (prior : boundedWidth W db) (kw : k≤W)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (fal : Falsifiable target) :
    ∃ ss out,run db ss=some out ∧ Covered [target] out ∧
      ss.length+1≤2^(localScope k target).length ∧ boundedWidth W out := by
  apply local_split_trace (vars := List.range k) covered prior (by simpa using kw)
    (fun l hl => List.mem_range.mpr (tb l hl))
    (fun x hx => (List.mem_filter.mp hx).1) (List.nodup_range.filter _)
  · intro x hx l hl e
    exact target_not_eliminated hl (e.symm ▸ hx)
  · intro c hc l hl
    by_cases e : l.index∈localScope k target
    · exact .inl e
    · exact .inr (retained_target_index (bd c hc l hl) e)
  · exact entails
  · exact fal


/-- Local alphabet consisting of arbitrary actual wire indices.
Repeated wire aliases in the supplied list are removed before
splitting. No injective renaming or ambient index bound is needed. -/
def remainingIndices (vars : List Nat) (target : Clause) : List Nat :=
  vars.eraseDups.filter fun i => !(target.any fun l => l.index==i)

theorem local_split_on {W : Nat} {f db : Formula} {target : Clause}
    (vars : List Nat) (size : vars.length≤W)
    (bd : ∀ c∈f,∀ l∈c,l.index∈vars) (tb : ∀ l∈target,l.index∈vars)
    (covered : Covered f db) (prior : boundedWidth W db)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (fal : Falsifiable target) :
    ∃ ss out,run db ss=some out ∧ Covered [target] out ∧
      ss.length+1≤2^(remainingIndices vars target).length ∧ boundedWidth W out := by
  apply local_split_trace (vars := vars) covered prior size tb
    (fun x hx => List.mem_eraseDups.mp (List.mem_filter.mp hx).1)
    ((PvsNP.CutRank.nodup_unique vars).filter _)
  · intro x hx l hl eq
    have yes : target.any (fun l => l.index==x)=true :=
      List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    have no := (List.mem_filter.mp hx).2
    simp [yes] at no
  · intro c hc l hl
    by_cases y : target.any (fun t => t.index==l.index)=true
    · obtain ⟨u,hu,e⟩ := List.any_eq_true.mp y
      exact .inr ⟨u,hu,by simpa using e⟩
    · exact .inl (List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (bd c hc l hl),by simp [y]⟩)
  · exact entails
  · exact fal

theorem remaining_indices_length (vars : List Nat) (target : Clause) :
    (remainingIndices vars target).length≤vars.length :=
  Nat.le_trans (List.length_filter_le _ _) ((PvsNP.CutRank.nodup_unique vars).length_le_of_subset
    (fun _ hc => List.mem_eraseDups.mp hc))

theorem local_split_on_coarse {W k : Nat} {f db : Formula} {target : Clause}
    (vars : List Nat) (size : vars.length≤k) (kw : k≤W)
    (bd : ∀ c∈f,∀ l∈c,l.index∈vars) (tb : ∀ l∈target,l.index∈vars)
    (covered : Covered f db) (prior : boundedWidth W db)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (fal : Falsifiable target) :
    ∃ ss out,run db ss=some out ∧ Covered [target] out ∧
      ss.length+1≤2^k ∧ boundedWidth W out := by
  obtain ⟨ss,out,ok,sub,len,ow⟩ := local_split_on vars (Nat.le_trans size kw) bd tb covered prior entails fal
  exact ⟨ss,out,ok,sub,Nat.le_trans len (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (remaining_indices_length vars target) size)),ow⟩

end PvsNP.CNF.ResolutionProof
