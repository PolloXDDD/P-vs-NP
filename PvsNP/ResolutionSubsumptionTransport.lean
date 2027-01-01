import PvsNP.ResolutionLocalTransport

/-! A local proof may be embedded even when the ambient premises are
strict subclauses of the desired local premises. Missing pivots are
handled by reusing the stronger parent, not by a weakening rule. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (has strip resolve)

def Subclause (a b : Clause) : Prop := ∀ l∈a,l∈b

def Covered (f db : Formula) : Prop := ∀ c∈f,∃ a∈db,Subclause a c

theorem subclause_trans {a b c : Clause} (h : Subclause a b) (g : Subclause b c) :
    Subclause a c := fun l hl => g l (h l hl)

theorem covered_mono {f db out : Formula} (h : Covered f db)
    (inc : ∀ c∈db,c∈out) : Covered f out :=
  fun c hc => by obtain ⟨a,ha,sub⟩ := h c hc; exact ⟨a,inc a ha,sub⟩

theorem subclause_has {p q : Clause} {x : Nat} {b : Bool}
    (h : Subclause p q) (yes : has x b p=true) : has x b q=true := by
  obtain ⟨l,hl,e,s⟩ := (VariableElimination.has_exact x b p).mp yes
  exact (VariableElimination.has_exact x b q).mpr ⟨l,h l hl,e,s⟩

theorem subclause_nohas {p q : Clause} {x : Nat} {b : Bool}
    (h : Subclause p q) (no : has x b q=false) : has x b p=false := by
  cases e : has x b p
  · rfl
  · have bad := subclause_has h e
    simp [no] at bad

theorem subclause_strip {p q : Clause} (h : Subclause p q) (x : Nat) :
    Subclause (strip x p) (strip x q) := by
  intro l hl
  obtain ⟨hm,keep⟩ := List.mem_filter.mp hl
  exact List.mem_filter.mpr ⟨h l hm,keep⟩

theorem subclause_resolve {p p' q q' : Clause} (hp : Subclause p' p) (hq : Subclause q' q) (x : Nat) :
    Subclause (resolve x p' q') (resolve x p q) := by
  intro l hl
  rcases List.mem_append.mp hl with h|h
  · exact List.mem_append_left _ (subclause_strip hp x l h)
  · exact List.mem_append_right _ (subclause_strip hq x l h)

/-- Under regular source validity, missing pivot means the stronger
parent already subsumes the desired resolvent. Otherwise one actual
numbered resolution step suffices. -/
theorem resolve_covered {db : Formula} {p q p' q' : Clause} {x : Nat}
    (valid : valid x p q=true) (hp : p'∈db) (hq : q'∈db)
    (ps : Subclause p' p) (qs : Subclause q' q) :
    ∃ ss out c,run db ss=some out ∧ c∈out ∧ Subclause c (resolve x p q) ∧ ss.length≤1 := by
  obtain ⟨_,pf,_,qt⟩ := (valid_iff x p q).mp valid
  have pfalse := subclause_nohas ps pf
  have qtrue := subclause_nohas qs qt
  cases pt : has x true p' with
  | false =>
    have absent := VariableElimination.strip_absent pt pfalse
    have sub := subclause_strip ps x
    rw [absent] at sub
    exact ⟨[],db,p',rfl,hp,fun l hl => List.mem_append_left _ (sub l hl),by simp⟩
  | true =>
    cases qf : has x false q' with
    | false =>
      have absent := VariableElimination.strip_absent qtrue qf
      have sub := subclause_strip qs x
      rw [absent] at sub
      exact ⟨[],db,q',rfl,hq,fun l hl => List.mem_append_right _ (sub l hl),by simp⟩
    | true =>
      have v := (valid_iff x p' q').mpr ⟨pt,pfalse,qf,qtrue⟩
      let s := pairStep db x (p',q')
      have ok : step db s=some (db++[resolve x p' q']) := by
        simpa [s,pairClause] using pair_step_run (db := db) [] x (p',q') hp hq v
      exact ⟨[s],db++[resolve x p' q'],resolve x p' q',by simp [run,ok],by simp,
        subclause_resolve ps qs x,by simp⟩

theorem run_covered {f g db : Formula} {ss : List Step}
    (covered : Covered f db) (h : run f ss=some g) :
    ∃ ts out,run db ts=some out ∧ Covered g out ∧ ts.length≤ss.length := by
  induction ss generalizing f db with
  | nil =>
    simp [run] at h
    subst g
    exact ⟨[],db,rfl,covered,by simp⟩
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some v =>
      have rest : run v ss=some g := by simpa [run,e] using h
      obtain ⟨p,q,ep,eq,valid,vdef⟩ := step_spec e
      obtain ⟨p',hp,ps⟩ := covered p (List.mem_of_getElem? ep)
      obtain ⟨q',hq,qs⟩ := covered q (List.mem_of_getElem? eq)
      obtain ⟨ts,next,c,ok,mem,sub,bound⟩ := resolve_covered valid hp hq ps qs
      have nc : Covered v next := by
        intro d hd
        rw [vdef] at hd
        rcases List.mem_append.mp hd with old|new
        · exact covered_mono covered (run_subset ok) d old
        · simp at new
          subst d
          exact ⟨c,mem,sub⟩
      obtain ⟨tail,out,done,oc,len⟩ := ih nc rest
      refine ⟨ts++tail,out,?_,oc,?_⟩
      · rw [run_append,ok]
        exact done
      · simp only [List.length_append,List.length_cons]
        omega

/-- Local derivability remains available from subclauses of the
renamed premises, and returns a subclause of the renamed target. -/
theorem embed_covered_consequence {k C : Nat} {r : Nat→Nat} {f db : Formula} {target : Clause}
    (inj : InjectiveBelow k r) (bd : BooleanPolynomial.Bounded k f) (count : f.length≤C)
    (covered : Covered (rename r f) db)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → VariableElimination.holds a target)
    (falsifies : ∃ a : Nat→Bool,∀ l∈target,a l.index≠l.positive) :
    ∃ ts out c,run db ts=some out ∧ c∈out ∧ Subclause c (target.map (renameLit r)) ∧
      ts.length≤localSteps C k := by
  obtain ⟨ss,g,c,runok,mem,subset,bound⟩ := local_consequence bd count entails falsifies
  obtain ⟨ts,out,ok,cov,len⟩ := run_covered covered (run_rename inj bd runok)
  obtain ⟨a,ha,sub⟩ := cov (c.map (renameLit r)) (List.mem_map.mpr ⟨c,mem,rfl⟩)
  have len' : ts.length≤ss.length := by simpa using len
  refine ⟨ts,out,a,ok,ha,subclause_trans sub ?_,Nat.le_trans len' bound⟩
  intro l hl
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  exact List.mem_map.mpr ⟨q,subset q hq,rfl⟩

end PvsNP.CNF.ResolutionProof
