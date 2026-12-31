import PvsNP.ResolutionCodeBounds

/-! Executable complete proof generation by exact variable elimination.
The active projected formula is separate from the persistent database
of already justified clauses. Each elimination pair gets actual
earlier database indices. There is no uniform polynomial proof-size
or proof-search claim. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (positive negative untouched resolve eliminate eliminateMany)

def locate (db : Formula) (c : Clause) : Nat :=
  (db.findIdx? (fun d => decide (d=c))).getD db.length

theorem locate_correct {db : Formula} {c : Clause} (hc : c∈db) :
    db[locate db c]?=some c := by
  let i := db.findIdx (fun d => decide (d=c))
  have hi : db.findIdx? (fun d => decide (d=c))=some i :=
    List.findIdx?_eq_some_of_exists ⟨c,hc,by simp⟩
  have h := List.of_findIdx?_eq_some hi
  unfold locate
  rw [hi]
  change db[i]?=some c
  cases e : db[i]? with
  | none => simp [e] at h
  | some d => simpa [e] using h

def pairs (x : Nat) (f : Formula) : List (Clause × Clause) :=
  (positive x f).flatMap fun p => (negative x f).map fun n => (p,n)

def pairStep (db : Formula) (x : Nat) (z : Clause × Clause) : Step :=
  ⟨x,locate db z.1,locate db z.2⟩

def pairClause (x : Nat) (z : Clause × Clause) : Clause := resolve x z.1 z.2

theorem pair_step_run {db : Formula} (extra : Formula) (x : Nat) (z : Clause × Clause)
    (hp : z.1∈db) (hn : z.2∈db) (hv : valid x z.1 z.2=true) :
    step (db++extra) (pairStep db x z)=some (db++extra++[pairClause x z]) := by
  have p := locate_correct hp
  have n := locate_correct hn
  have pi := (List.getElem?_eq_some_iff.mp p).1
  have ni := (List.getElem?_eq_some_iff.mp n).1
  simp [step,pairStep,List.getElem?_append_left pi,List.getElem?_append_left ni,p,n,hv,pairClause]

theorem run_pairs (db extra : Formula) (x : Nat) (zs : List (Clause × Clause))
    (h : ∀ z∈zs,z.1∈db ∧ z.2∈db ∧ valid x z.1 z.2=true) :
    run (db++extra) (zs.map (pairStep db x))=
      some (db++extra++zs.map (pairClause x)) := by
  induction zs generalizing extra with
  | nil => simp [run]
  | cons z zs ih =>
    obtain ⟨hp,hn,hv⟩ := h z (by simp)
    have st := pair_step_run extra x z hp hn hv
    have rest := ih (extra++[pairClause x z]) (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons,run,st,Option.bind_some]
    simpa [List.append_assoc] using rest

theorem pair_valid {f db : Formula} {x : Nat} (inc : ∀ c∈f,c∈db)
    (z : Clause × Clause) (hz : z∈pairs x f) :
    z.1∈db ∧ z.2∈db ∧ valid x z.1 z.2=true := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hz
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
  obtain ⟨pf,pt,pfalse⟩ := (VariableElimination.mem_positive x f p).mp hp
  obtain ⟨nf,nt,nfalse⟩ := (VariableElimination.mem_negative x f n).mp hn
  exact ⟨inc p pf,inc n nf,(valid_iff _ _ _).mpr ⟨pt,pfalse,nt,nfalse⟩⟩

theorem pair_project {f db : Formula} (x : Nat) (inc : ∀ c∈f,c∈db) :
    ∀ c∈eliminate x f,c∈db++(pairs x f).map (pairClause x) := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact List.mem_append.mpr (.inl (inc c ((VariableElimination.mem_untouched x f c).mp h).1))
  · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    apply List.mem_append.mpr
    right
    apply List.mem_map.mpr
    exact ⟨(p,n),List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨n,hn,rfl⟩⟩,rfl⟩

def pivotProof (x : Nat) (f db : Formula) : List Step :=
  (pairs x f).map (pairStep db x)

theorem pivot_proof_run {f db : Formula} (x : Nat) (inc : ∀ c∈f,c∈db) :
    run db (pivotProof x f db)=some (db++(pairs x f).map (pairClause x)) := by
  have h := run_pairs db [] x (pairs x f) (pair_valid inc)
  simpa [pivotProof] using h

/-- Process the tail first, matching eliminateMany exactly. -/
def construct : List Nat → Formula → Formula → Option (List Step × Formula)
  | [],_,db => some ([],db)
  | x::xs,f,db => do
    let (ss,g) ← construct xs f db
    let ts := pivotProof x (eliminateMany xs f) g
    let t ← run g ts
    return (ss++ts,t)

theorem construct_correct (xs : List Nat) (f db : Formula) (inc : ∀ c∈f,c∈db) :
    ∃ ss g,construct xs f db=some (ss,g) ∧ run db ss=some g ∧
      ∀ c∈eliminateMany xs f,c∈g := by
  induction xs with
  | nil => exact ⟨[],db,rfl,rfl,inc⟩
  | cons x xs ih =>
    obtain ⟨ss,g,ok,runok,sub⟩ := ih
    let p := pivotProof x (eliminateMany xs f) g
    let t := g++(pairs x (eliminateMany xs f)).map (pairClause x)
    have e : run g p=some t := pivot_proof_run x sub
    refine ⟨ss++p,t,?_,?_,pair_project x sub⟩
    · simp [construct,ok,p,e,t]
    · simp [run_append,runok,e]

def generate (f : Formula) : Option (List Step × Formula) :=
  construct (List.range (formulaCode f).length) f f

def generateWord (f : Formula) : Option Bits := do
  let (ss,g) ← generate f
  if g.any List.isEmpty then
    some (encodeProof (BooleanPolynomial.Refutation.width g) ss)
  else none

theorem generate_correct (f : Formula) :
    ∃ ss g,generate f=some (ss,g) ∧ run f ss=some g ∧
      ∀ c∈eliminateMany (List.range (formulaCode f).length) f,c∈g :=
  construct_correct _ _ _ (fun _ hc => hc)

theorem generate_word_sound {f : Formula} {w : Bits} (h : generateWord f=some w) :
    verifyWord f w=true := by
  obtain ⟨ss,g,ok,runok,_⟩ := generate_correct f
  unfold generateWord at h
  rw [ok] at h
  change (if g.any List.isEmpty then some (encodeProof (BooleanPolynomial.Refutation.width g) ss)
    else none)=some w at h
  split at h
  · rename_i em
    have e := Option.some.inj h
    subst w
    rw [verifyWord,proof_roundtrip]
    have fits := max_width_fits g
    have first : FitsWidth (BooleanPolynomial.Refutation.width g) f :=
      fun c hc => fits c (run_subset runok c hc)
    simp [verifyCapped,(width_ok_iff _ _).mpr first,capped_run_of_original runok fits,em]
  · contradiction

theorem generate_word_complete {f : Formula} (unsat : ¬Satisfiable f) :
    ∃ w,generateWord f=some w ∧ verifyWord f w=true := by
  obtain ⟨ss,g,ok,runok,sub⟩ := generate_correct f
  let xs := List.range (formulaCode f).length
  have ne : eliminateMany xs f≠[] := by
    intro e
    apply unsat
    apply (eliminateMany_sat xs f).mp
    rw [e]
    exact ⟨fun _ => false,by simp⟩
  have em : []∈g := by
    cases e : eliminateMany xs f with
    | nil => exact False.elim (ne e)
    | cons c cs =>
      have hc : c∈eliminateMany xs f := by simp [e]
      have emp := all_variables_eliminated f c hc
      rw [←emp]
      exact sub c hc
  let w := encodeProof (BooleanPolynomial.Refutation.width g) ss
  have h : generateWord f=some w := by
    simp [generateWord,ok,w,List.any_eq_true,List.isEmpty_iff,em]
  exact ⟨w,h,generate_word_sound h⟩

theorem generated_iff_unsat (f : Formula) :
    (∃ w,generateWord f=some w) ↔ ¬Satisfiable f :=
  ⟨fun ⟨_,h⟩ => word_sound (generate_word_sound h),
    fun h => by obtain ⟨w,e,_⟩ := generate_word_complete h; exact ⟨w,e⟩⟩

end PvsNP.CNF.ResolutionProof
