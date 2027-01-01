import PvsNP.ResolutionLocalConsequence

/-! Exact transport of actual numbered local resolution traces.
A finite injective renaming changes wire indices without increasing
the number of resolution steps. An ambient database may contain
unrelated clauses; only actual earlier references are used. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (has strip resolve)
open BooleanPolynomial (Bounded)

def InjectiveBelow (k : Nat) (r : Nat→Nat) : Prop :=
  ∀ i j, i<k → j<k → r i=r j → i=j

theorem rename_has {k x : Nat} {r : Nat→Nat} {c : Clause}
    (inj : InjectiveBelow k r) (hx : x<k) (bd : ∀ l∈c,l.index<k) (b : Bool) :
    has (r x) b (c.map (renameLit r))=has x b c := by
  apply Bool.eq_iff_iff.mpr
  rw [VariableElimination.has_exact,VariableElimination.has_exact]
  constructor
  · rintro ⟨l,hl,e,s⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    exact ⟨q,hq,inj _ _ (bd q hq) hx e,s⟩
  · rintro ⟨l,hl,e,s⟩
    exact ⟨renameLit r l,List.mem_map.mpr ⟨l,hl,rfl⟩,congrArg r e,s⟩

theorem rename_strip {k x : Nat} {r : Nat→Nat} {c : Clause}
    (inj : InjectiveBelow k r) (hx : x<k) (bd : ∀ l∈c,l.index<k) :
    strip (r x) (c.map (renameLit r))=(strip x c).map (renameLit r) := by
  unfold strip
  rw [List.filter_map]
  apply congrArg (List.map (renameLit r))
  apply List.filter_congr
  intro l hl
  have exactEq : r l.index=r x ↔ l.index=x := ⟨inj _ _ (bd l hl) hx,congrArg r⟩
  change (r l.index != r x)=(l.index != x)
  by_cases h : l.index=x
  · simp [h]
  · have ne : r l.index≠r x := fun e => h (exactEq.mp e)
    rw [bne_iff_ne.mpr ne,bne_iff_ne.mpr h]

theorem rename_resolve {k x : Nat} {r : Nat→Nat} {p q : Clause}
    (inj : InjectiveBelow k r) (hx : x<k)
    (pb : ∀ l∈p,l.index<k) (qb : ∀ l∈q,l.index<k) :
    resolve (r x) (p.map (renameLit r)) (q.map (renameLit r))=
      (resolve x p q).map (renameLit r) := by
  simp [resolve,rename_strip inj hx pb,rename_strip inj hx qb]

theorem rename_valid {k x : Nat} {r : Nat→Nat} {p q : Clause}
    (inj : InjectiveBelow k r) (hx : x<k)
    (pb : ∀ l∈p,l.index<k) (qb : ∀ l∈q,l.index<k) :
    valid (r x) (p.map (renameLit r)) (q.map (renameLit r))=valid x p q := by
  simp [valid,rename_has inj hx pb,rename_has inj hx qb]

def renameStep (r : Nat→Nat) (s : Step) : Step := ⟨r s.pivot,s.pos,s.neg⟩

theorem step_rename {k : Nat} {r : Nat→Nat} {f g : Formula} {s : Step}
    (inj : InjectiveBelow k r) (bd : Bounded k f) (h : step f s=some g) :
    step (rename r f) (renameStep r s)=some (rename r g) := by
  obtain ⟨p,q,ep,eq,v,rfl⟩ := step_spec h
  have pb := bd p (List.mem_of_getElem? ep)
  have qb := bd q (List.mem_of_getElem? eq)
  have hx := BooleanPolynomial.Calculus.Closure.valid_pivot_bounded pb v
  simp [step,rename,renameStep,ep,eq,rename_valid inj hx pb qb,v,rename_resolve inj hx pb qb]

theorem run_rename {k : Nat} {r : Nat→Nat} {f g : Formula} {ss : List Step}
    (inj : InjectiveBelow k r) (bd : Bounded k f) (h : run f ss=some g) :
    run (rename r f) (ss.map (renameStep r))=some (rename r g) := by
  induction ss generalizing f with
  | nil => simp [run] at h; subst g; rfl
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some v =>
      have tail : run v ss=some g := by simpa [run,e] using h
      simp only [List.map_cons,run,step_rename inj bd e,Option.bind_some]
      exact ih (Mask.step_bounded e bd) tail

/-- Embed each local step by its resolved premise clauses rather
than assuming that local and ambient input numbering coincide. -/
def embedRun : Formula → Formula → List Step → Option (List Step × Formula)
  | _,db,[] => some ([],db)
  | f,db,s::ss => do
    let p ← f[s.pos]?
    let q ← f[s.neg]?
    let nextLocal ← step f s
    let v := pairStep db s.pivot (p,q)
    let nextGlobal ← step db v
    let (tail,g) ← embedRun nextLocal nextGlobal ss
    some (v::tail,g)

theorem embed_run_exact {f g db : Formula} {ss : List Step}
    (inc : ∀ c∈f,c∈db) (h : run f ss=some g) :
    ∃ ts out,embedRun f db ss=some (ts,out) ∧ run db ts=some out ∧
      ts.length=ss.length ∧ (∀ c∈g,c∈out) := by
  induction ss generalizing f db with
  | nil =>
    simp [run] at h
    subst g
    exact ⟨[],db,rfl,rfl,rfl,inc⟩
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some v =>
      have rest : run v ss=some g := by simpa [run,e] using h
      obtain ⟨p,q,ep,eq,valid,vdef⟩ := step_spec e
      let t := pairStep db s.pivot (p,q)
      let next := db++[resolve s.pivot p q]
      have st : step db t=some next := by
        have a := pair_step_run (db := db) [] s.pivot (p,q) (inc p (List.mem_of_getElem? ep))
          (inc q (List.mem_of_getElem? eq)) valid
        simpa [t,next,pairClause] using a
      have nextInc : ∀ c∈v,c∈next := by
        intro c hc
        rw [vdef] at hc
        rcases List.mem_append.mp hc with old|new
        · exact List.mem_append_left _ (inc c old)
        · exact List.mem_append_right _ new
      obtain ⟨ts,out,compiled,runok,len,sub⟩ := ih nextInc rest
      refine ⟨t::ts,out,?_,?_,by simp [len],sub⟩
      · simp only [embedRun,ep,eq,e]
        change (step db t).bind (fun nextGlobal => (embedRun v nextGlobal ss).bind
          (fun pair => some (t::pair.1,pair.2)))=some (t::ts,out)
        rw [st]
        simp [compiled]
      · simp [run,st,runok]

/-- Local derivability transfers into any larger database containing
the renamed premise clauses. The exact number of numbered steps is
preserved, irrespective of the sizes/indices of unrelated rows. -/
theorem local_trace_transport {k : Nat} {r : Nat→Nat} {f g db : Formula} {ss : List Step}
    (inj : InjectiveBelow k r) (bd : Bounded k f)
    (inc : ∀ c∈f,c.map (renameLit r)∈db) (h : run f ss=some g) :
    ∃ ts out,run db ts=some out ∧ ts.length=ss.length ∧
      (∀ c∈g,c.map (renameLit r)∈out) := by
  have runok := run_rename inj bd h
  have sub : ∀ c∈rename r f,c∈db := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact inc a ha
  obtain ⟨ts,out,_,proof,len,mem⟩ := embed_run_exact sub runok
  refine ⟨ts,out,proof,by simpa using len,?_⟩
  intro c hc
  exact mem _ (List.mem_map.mpr ⟨c,hc,rfl⟩)

/-- Combine bounded local consequence and proof transport. Only a
subclause is guaranteed; no weakening axiom is silently inserted. -/
theorem embed_local_consequence {k C : Nat} {r : Nat→Nat} {f db : Formula} {target : Clause}
    (inj : InjectiveBelow k r) (bd : Bounded k f) (count : f.length≤C)
    (inc : ∀ c∈f,c.map (renameLit r)∈db)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → VariableElimination.holds a target)
    (falsifies : ∃ a : Nat→Bool,∀ l∈target,a l.index≠l.positive) :
    ∃ ts out c,run db ts=some out ∧ c∈out ∧
      (∀ l∈c,l∈target.map (renameLit r)) ∧ ts.length≤localSteps C k := by
  obtain ⟨ss,g,c,runok,mem,subset,bound⟩ := local_consequence bd count entails falsifies
  obtain ⟨ts,out,ok,len,sub⟩ := local_trace_transport inj bd inc runok
  refine ⟨ts,out,c.map (renameLit r),ok,sub c mem,?_,by rwa [len]⟩
  intro l hl
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  exact List.mem_map.mpr ⟨a,subset a ha,rfl⟩

end PvsNP.CNF.ResolutionProof
