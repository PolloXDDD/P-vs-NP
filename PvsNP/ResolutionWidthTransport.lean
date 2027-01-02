import PvsNP.BooleanPCWireSparsity
import PvsNP.ResolutionClauseInput

/-! Width-preserving subsumption transport into real numbered proofs.
The ambient database may include unrelated rows. A new resolvent is
a subclause of its intended local conclusion, never a weakening. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (has strip resolve holds)
open BooleanPolynomial.Calculus.Closure (clauseWidth boundedWidth scope_member)

theorem subclause_width {p q : Clause} (h : Subclause p q) :
    clauseWidth p≤clauseWidth q := by
  apply (PvsNP.CutRank.nodup_unique (p.map Literal.index)).length_le_of_subset
  intro i hi
  obtain ⟨l,hl,rfl⟩ := scope_member.mp hi
  exact scope_member.mpr ⟨l,h l hl,rfl⟩

theorem width_from_indices {c : Clause} {xs : List Nat}
    (bd : ∀ l∈c,l.index∈xs) : clauseWidth c≤xs.length := by
  apply (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
  intro i hi
  obtain ⟨l,hl,rfl⟩ := scope_member.mp hi
  exact bd l hl

theorem width_append_iff {W : Nat} {f g : Formula} :
    boundedWidth W (f++g) ↔ boundedWidth W f ∧ boundedWidth W g := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨a,b⟩ c hc
    exact (List.mem_append.mp hc).elim (a c) (b c)

theorem width_mono {W V : Nat} {f : Formula} (h : boundedWidth W f) (le : W≤V) :
    boundedWidth V f := fun c hc => Nat.le_trans (h c hc) le

theorem width_bounded {k : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded k f) :
    boundedWidth k f := by
  intro c hc
  exact Nat.le_trans (width_from_indices (xs := List.range k)
    (fun l hl => List.mem_range.mpr (bd c hc l hl))) (by simp)

theorem rename_width_bounded {k : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded k f)
    (r : Nat→Nat) : boundedWidth k (rename r f) := by
  intro c hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  exact Nat.le_trans (width_from_indices (xs := (List.range k).map r) (by
    intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨v.index,List.mem_range.mpr (bd p hp v hv),rfl⟩)) (by simp)

theorem resolve_covered_width {W : Nat} {db : Formula} {p q p' q' : Clause} {x : Nat}
    (valid : valid x p q=true) (hp : p'∈db) (hq : q'∈db)
    (ps : Subclause p' p) (qs : Subclause q' q)
    (prior : boundedWidth W db) (rw : clauseWidth (resolve x p q)≤W) :
    ∃ ss out c,run db ss=some out ∧ c∈out ∧ Subclause c (resolve x p q) ∧
      ss.length≤1 ∧ boundedWidth W out := by
  obtain ⟨_,pf,_,qt⟩ := (valid_iff x p q).mp valid
  have pfalse := subclause_nohas ps pf
  have qtrue := subclause_nohas qs qt
  cases pt : has x true p' with
  | false =>
    have absent := VariableElimination.strip_absent pt pfalse
    have sub := subclause_strip ps x
    rw [absent] at sub
    exact ⟨[],db,p',rfl,hp,fun l hl => List.mem_append_left _ (sub l hl),by simp,prior⟩
  | true =>
    cases qf : has x false q' with
    | false =>
      have absent := VariableElimination.strip_absent qtrue qf
      have sub := subclause_strip qs x
      rw [absent] at sub
      exact ⟨[],db,q',rfl,hq,fun l hl => List.mem_append_right _ (sub l hl),by simp,prior⟩
    | true =>
      have v := (valid_iff x p' q').mpr ⟨pt,pfalse,qf,qtrue⟩
      let s := pairStep db x (p',q')
      have ok : step db s=some (db++[resolve x p' q']) := by
        simpa [s,pairClause] using pair_step_run (db := db) [] x (p',q') hp hq v
      have sub := subclause_resolve ps qs x
      refine ⟨[s],db++[resolve x p' q'],resolve x p' q',by simp [run,ok],by simp,sub,by simp,?_⟩
      apply width_append_iff.mpr
      refine ⟨prior,?_⟩
      intro c hc
      simp at hc
      subst c
      exact Nat.le_trans (subclause_width sub) rw

theorem resolution_into_width {W : Nat} {db : Formula} {p q t : Clause} {x : Nat}
    (hp : Covered [p] db) (hq : Covered [q] db) (v : valid x p q=true)
    (sub : Subclause (resolve x p q) t) (prior : boundedWidth W db)
    (tw : clauseWidth t≤W) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [t] out ∧ boundedWidth W out := by
  obtain ⟨a,ha,ap⟩ := hp p (by simp)
  obtain ⟨b,hb,bq⟩ := hq q (by simp)
  obtain ⟨ss,out,c,ok,mem,hs,len,width⟩ := resolve_covered_width v ha hb ap bq prior
    (Nat.le_trans (subclause_width sub) tw)
  exact ⟨ss,out,ok,len,singleton_weaken (singleton_covered mem) (subclause_trans hs sub),width⟩

theorem run_covered_width {W : Nat} {f g db : Formula} {ss : List Step}
    (covered : Covered f db) (h : run f ss=some g)
    (prior : boundedWidth W db) (target : boundedWidth W g) :
    ∃ ts out,run db ts=some out ∧ Covered g out ∧ ts.length≤ss.length ∧ boundedWidth W out := by
  induction ss generalizing f db with
  | nil =>
    simp [run] at h
    subst g
    exact ⟨[],db,rfl,covered,by simp,prior⟩
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some v =>
      have rest : run v ss=some g := by simpa [run,e] using h
      obtain ⟨p,q,ep,eq,valid,vdef⟩ := step_spec e
      obtain ⟨p',hp,ps⟩ := covered p (List.mem_of_getElem? ep)
      obtain ⟨q',hq,qs⟩ := covered q (List.mem_of_getElem? eq)
      have rw : clauseWidth (resolve s.pivot p q)≤W := target _ (run_subset rest _ (by rw [vdef]; simp))
      obtain ⟨ts,next,c,ok,mem,sub,bound,nw⟩ := resolve_covered_width valid hp hq ps qs prior rw
      have nc : Covered v next := by
        intro d hd
        rw [vdef] at hd
        rcases List.mem_append.mp hd with old|new
        · exact covered_mono covered (run_subset ok) d old
        · simp at new
          subst d
          exact ⟨c,mem,sub⟩
      obtain ⟨tail,out,done,oc,len,ow⟩ := ih nc rest nw
      refine ⟨ts++tail,out,?_,oc,?_,ow⟩
      · rw [run_append,ok]
        exact done
      · simp only [List.length_append,List.length_cons]
        omega

/-- Fixed-variable local consequences embed with actual width at most
the local alphabet size (or the previous ambient width). -/
theorem embed_covered_consequence_width {k C W : Nat} {r : Nat→Nat}
    {f db : Formula} {target : Clause}
    (inj : InjectiveBelow k r) (bd : BooleanPolynomial.Bounded k f) (count : f.length≤C)
    (covered : Covered (rename r f) db) (prior : boundedWidth W db) (kw : k≤W)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (falsifies : ∃ a : Nat→Bool,∀ l∈target,a l.index≠l.positive) :
    ∃ ts out c,run db ts=some out ∧ c∈out ∧ Subclause c (target.map (renameLit r)) ∧
      ts.length≤localSteps C k ∧ boundedWidth W out := by
  obtain ⟨ss,g,c,runok,mem,subset,bound⟩ := local_consequence bd count entails falsifies
  have source := width_mono (rename_width_bounded (Mask.run_bounded runok bd) r) kw
  obtain ⟨ts,out,ok,cov,len,ow⟩ := run_covered_width covered (run_rename inj bd runok) prior source
  obtain ⟨a,ha,sub⟩ := cov (c.map (renameLit r)) (List.mem_map.mpr ⟨c,mem,rfl⟩)
  have len' : ts.length≤ss.length := by simpa using len
  refine ⟨ts,out,a,ok,ha,subclause_trans sub ?_,Nat.le_trans len' bound,ow⟩
  intro l hl
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  exact List.mem_map.mpr ⟨q,subset q hq,rfl⟩

end PvsNP.CNF.ResolutionProof
