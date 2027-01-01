import PvsNP.ResolutionTraceEncode

/-! The rectangular proof format is complete for every UNSAT
canonical formula. The actual complete resolution generator
can emit these words; exponential search or certificate size
is not excluded. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Trace
open Mask (Row DB Rect dbBits)

theorem header_encode (q : Nat) (f : Formula) (ss : List Step) (g : DB) :
    headerOK (encode q f ss g)=true ∧
      readShape (encode q f ss g)=⟨q,f.length,ss.length⟩ ∧
      payload (encode q f ss g)=encodePayload q f ss g := by
  have e : encode q f ss g=
      ResolutionProof.unary q++(ResolutionProof.unary f.length++
        (ResolutionProof.unary ss.length++encodePayload q f ss g)) := by
    simp [encode,encodeNats,List.append_assoc]
  rw [e]
  constructor
  · simp only [headerOK,Mask.tails,Mask.drop_unary,Mask.delim_unary,beq_self_eq_true,Bool.and_true]
  · simp [readShape,payload,Mask.tails,Mask.field,Mask.drop_unary,Mask.leading_unary]

theorem payload_length (q : Nat) (f : Formula) (ss : List Step) (g : DB)
    (fit : ∀ c∈f,∀ l∈c,l.index≤q) (rect : Rect (q+1) g)
    (len : g.length=f.length+ss.length)
    (fields : ∀ s∈ss,s.pivot≤q ∧ s.pos≤q ∧ s.neg≤q) :
    (encodePayload q f ss g).length=(Shape.mk q f.length ss.length).payloadSize := by
  simp [encodePayload,original_code_length q f fit,Mask.db_bits_length rect,
    steps_code_length q ss fields,len,Shape.payloadSize,Shape.origSize,Shape.slotSize,
    Shape.dbSize,Shape.width,Shape.rows,Shape.stepSize,Nat.add_assoc]

theorem encoded_body (q : Nat) (f : Formula) (ss : List Step) (g : DB)
    (size : ∀ c∈f,c.length≤q) (fit : ∀ c∈f,∀ l∈c,l.index≤q)
    (input : (formulaCode f).length≤q) (count : f.length+ss.length≤q)
    (fields : ∀ s∈ss,s.pivot≤q ∧ s.pos≤q ∧ s.neg≤q)
    (rect : Rect (q+1) g)
    (run : Mask.run (q+1) (f.map (Mask.encodeRow (q+1))) ss=some g)
    (empty : g.any Mask.emptyRow=true) :
    bodyOK (formulaCode f) ⟨q,f.length,ss.length⟩ (encodePayload q f ss g)=true := by
  let s : Shape := ⟨q,f.length,ss.length⟩
  let p := encodePayload q f ss g
  let db := f.map (Mask.encodeRow (q+1))
  have tr := run_trace run
  have len : g.length=f.length+ss.length := by simpa using tr.length
  have orig : original s p=f := by
    simpa [s,p,encodePayload,List.append_assoc] using original_decode q f ss.length (dbBits g++encodeSteps q ss) size fit
  have gdecode : getDB s p=g := getDB_encode q f ss g fit rect len
  have sdecode : getSteps s p=ss := getSteps_encode q f ss g fit rect len fields
  have ini : (List.finRange s.m).all (fun j => initialOK s p j.val)=true := by
    apply (begin_exact s p).mpr
    rw [gdecode,orig]
    simpa [s,Shape.width] using tr.begin_eq
  have der : (List.finRange s.d).all (fun j => derivedOK s p j.val)=true := by
    apply List.all_eq_true.mpr
    intro j _
    apply (derived_exact s p j.val j.isLt).mpr
    have e := tr.local_eq j.val j.isLt
    have st : ss[j.val]=getStep s p j.val := by
      have er := congrArg (fun a : List Step => a[j.val]?) sdecode
      rw [List.getElem?_eq_getElem (by rw [steps_length]; exact j.isLt),step_at s p j.val j.isLt,
        List.getElem?_eq_getElem j.isLt] at er
      exact (Option.some.inj er).symm
    rw [←st,gdecode]
    simpa [s,Shape.width] using e
  have emp : (List.finRange s.rows).any (fun j => emptyOK s p j.val)=true := by
    obtain ⟨r,hr,eq⟩ := List.any_eq_true.mp empty
    obtain ⟨j,hj,er⟩ := List.getElem_of_mem hr
    have lt : j<s.rows := by rwa [len] at hj
    have e : g[j]=getRow s.width (dbWord s p) j := by
      have er := congrArg (fun a : DB => a[j]?) gdecode
      rw [List.getElem?_eq_getElem (by rw [db_length]; exact lt),row_at s p j lt,
        List.getElem?_eq_getElem hj] at er
      exact (Option.some.inj er).symm
    refine List.any_eq_true.mpr ⟨⟨j,lt⟩,by simp,?_⟩
    rw [empty_exact,←e,er]
    exact eq
  change bodyOK (formulaCode f) s p=true
  have plen := payload_length q f ss g fit rect len fields
  have cq : s.rows≤s.q := count
  have iq : (formulaCode f).length≤s.q := input
  have pq : p.length=s.payloadSize := plen
  simp [bodyOK,iq,cq,pq,orig,ini,der,emp]

theorem encode_verified (q : Nat) (f : Formula) (ss : List Step) (g : DB)
    (size : ∀ c∈f,c.length≤q) (fit : ∀ c∈f,∀ l∈c,l.index≤q)
    (input : (formulaCode f).length≤q) (count : f.length+ss.length≤q)
    (fields : ∀ s∈ss,s.pivot≤q ∧ s.pos≤q ∧ s.neg≤q)
    (rect : Rect (q+1) g)
    (run : Mask.run (q+1) (f.map (Mask.encodeRow (q+1))) ss=some g)
    (empty : g.any Mask.emptyRow=true) :
    verify (formulaCode f) (encode q f ss g)=true := by
  obtain ⟨h,shape,payload⟩ := header_encode q f ss g
  simp [verify,h,shape,payload,encoded_body q f ss g size fit input count fields rect run empty]

def stepSum : List Step → Nat
  | [] => 0
  | s::ss => s.pivot+s.pos+s.neg+stepSum ss

theorem step_sum_bound (ss : List Step) (s : Step) (h : s∈ss) :
    s.pivot≤stepSum ss ∧ s.pos≤stepSum ss ∧ s.neg≤stepSum ss := by
  induction ss with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp only [stepSum]; omega
    · obtain ⟨a,b,c⟩ := ih h
      simp only [stepSum]; omega

def stepMax : List Step → Nat
  | [] => 0
  | s::ss => max (max s.pivot (max s.pos s.neg)) (stepMax ss)

theorem step_max_bound (ss : List Step) (s : Step) (h : s∈ss) :
    s.pivot≤stepMax ss ∧ s.pos≤stepMax ss ∧ s.neg≤stepMax ss := by
  induction ss with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp only [stepMax]; omega
    · obtain ⟨a,b,c⟩ := ih h
      simp only [stepMax]; omega

theorem step_max_sum (ss : List Step) : stepMax ss≤stepSum ss := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih => simp only [stepMax,stepSum]; omega

def chooseQ (f : Formula) (ss : List Step) : Nat :=
  max (formulaCode f).length (max (f.length+ss.length) (stepMax ss))

theorem clause_code_bound (f : Formula) (c : Clause) (hc : c∈f) :
    c.length≤(formulaCode f).length := by
  induction f with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp hc with rfl|h
    · change c.length≤(clauseCode c++formulaCode as).length
      rw [List.length_append,clause_length]
      omega
    · change c.length≤(clauseCode a++formulaCode as).length
      have e := ih h
      rw [List.length_append]
      omega

theorem bound_fit (f : Formula) (ss : List Step) :
    BooleanPolynomial.Bounded (chooseQ f ss+1) f := by
  intro c hc l hl
  have e := lit_lt_formula hc hl
  unfold chooseQ
  omega

def encodeChecked (f : Formula) (ss : List Step) (t : Formula) : Bits :=
  let q := chooseQ f ss
  encode q f ss (t.map (Mask.encodeRow (q+1)))

theorem checked_encode {f t : Formula} {ss : List Step}
    (run : ResolutionProof.run f ss=some t) (emp : []∈t) :
    verify (formulaCode f) (encodeChecked f ss t)=true := by
  let q := chooseQ f ss
  let g := t.map (Mask.encodeRow (q+1))
  have fit := bound_fit f ss
  have mf : Mask.run (q+1) (f.map (Mask.encodeRow (q+1))) ss=some g := by
    rw [Mask.run_exact _ _ _ fit,run]
    rfl
  have rct : Rect (q+1) g := by
    intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact Mask.row_length _ _
  have emp' : g.any Mask.emptyRow=true := by
    refine List.any_eq_true.mpr ⟨Mask.encodeRow (q+1) [],List.mem_map.mpr ⟨[],emp,rfl⟩,?_⟩
    rw [Mask.empty_encode _ _ (by simp)]
    rfl
  apply encode_verified q f ss g _ _ _ _ _ rct mf emp'
  · intro c hc
    have e := clause_code_bound f c hc
    dsimp [q,chooseQ]; omega
  · intro c hc l hl
    have e := lit_lt_formula hc hl
    dsimp [q,chooseQ]; omega
  · dsimp [q,chooseQ]; omega
  · dsimp [q,chooseQ]; omega
  · intro st hs
    obtain ⟨a,b,c⟩ := step_max_bound ss st hs
    dsimp [q,chooseQ]; omega

theorem complete {f : Formula} (h : ¬Satisfiable f) :
    ∃ w,verify (formulaCode f) w=true := by
  obtain ⟨ss,ok⟩ := ResolutionProof.complete h
  obtain ⟨g,run,empty⟩ := (verify_iff f ss).mp ok
  exact ⟨encodeChecked f ss g,checked_encode run empty⟩

theorem canonical_unsat_iff (x : Bits) :
    (∃ w,verify x w=true) ↔ ∃ f : Formula,formulaCode f=x ∧ ¬Satisfiable f := by
  constructor
  · rintro ⟨w,h⟩
    exact sound h
  · rintro ⟨f,rfl,h⟩
    exact complete h

def generateTrace (f : Formula) : Option Bits := do
  let (ss,g) ← ResolutionProof.generate f
  if g.any List.isEmpty then some (encodeChecked f ss g) else none

theorem generate_sound {f : Formula} {w : Bits} (h : generateTrace f=some w) :
    verify (formulaCode f) w=true := by
  obtain ⟨ss,g,e,run,_⟩ := generate_correct f
  unfold generateTrace at h
  rw [e] at h
  change (if g.any List.isEmpty then some (encodeChecked f ss g) else none)=some w at h
  split at h
  · rename_i emp
    have ww := Option.some.inj h
    subst w
    exact checked_encode run (by simpa [List.any_eq_true,List.isEmpty_iff] using emp)
  · contradiction

theorem generate_complete {f : Formula} (h : ¬Satisfiable f) :
    ∃ w,generateTrace f=some w := by
  obtain ⟨w,gen,_⟩ := generate_word_complete h
  obtain ⟨ss,g,e,run,_⟩ := generate_correct f
  unfold generateWord at gen
  rw [e] at gen
  change (if g.any List.isEmpty then some (encodeProof (BooleanPolynomial.Refutation.width g) ss)
    else none)=some w at gen
  split at gen
  · rename_i emp
    have hm : []∈g := by simpa [List.any_eq_true,List.isEmpty_iff] using emp
    exact ⟨encodeChecked f ss g,by simp [generateTrace,e,hm]⟩
  · contradiction

theorem generated_iff_unsat (f : Formula) :
    (∃ w,generateTrace f=some w) ↔ ¬Satisfiable f := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨t,e,u⟩ := sound (generate_sound h)
    have eq := formula_code_injective e
    exact eq ▸ u
  · exact generate_complete

end PvsNP.CNF.ResolutionProof.Trace
