import PvsNP.BooleanPCClauseInput

/-! Compile the existing numbered regular resolution checker into
fresh ordered gate declarations. Each resolution step appends
two pivot gates and three independently named clause chains. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open PvsNP.CircuitCNF (Gate WellFormed)
open VariableElimination (strip resolve)

structure NamedState where
  gates : List Gate
  blocks : List ClauseBlock

def NamedState.formula (st : NamedState) : Formula := st.blocks.map ClauseBlock.clause

def NamedState.next (start : Nat) (st : NamedState) : Nat := start+st.gates.length

def namedInit (start : Nat) (f : Formula) : NamedState :=
  ⟨packedGates start f,allocateClauses start f⟩

def stepClauses (x : Nat) (p n : Clause) : Formula :=
  [strip x p,strip x n,resolve x p n]

def stripLeftBlock (fresh x : Nat) (p : Clause) : ClauseBlock :=
  ⟨fresh+2,strip x p⟩

def stripRightBlock (fresh x : Nat) (p n : Clause) : ClauseBlock :=
  ⟨(stripLeftBlock fresh x p).wire+1,strip x n⟩

def resultBlock (fresh x : Nat) (p n : Clause) : ClauseBlock :=
  ⟨(stripRightBlock fresh x p n).wire+1,resolve x p n⟩

def stepGates (fresh x : Nat) (p n : Clause) : List Gate :=
  [literalGate ⟨x,true⟩,literalGate ⟨x,false⟩]++
    packedGates (fresh+2) (stepClauses x p n)

theorem step_blocks_exact (fresh x : Nat) (p n : Clause) :
    allocateClauses (fresh+2) (stepClauses x p n)=
      [stripLeftBlock fresh x p,stripRightBlock fresh x p n,resultBlock fresh x p n] := rfl

def namedExtend (start : Nat) (st : NamedState) (x : Nat) (p n : ClauseBlock) : NamedState :=
  ⟨st.gates++stepGates (st.next start) x p.clause n.clause,
   st.blocks++[resultBlock (st.next start) x p.clause n.clause]⟩

def namedStep (start : Nat) (st : NamedState) (s : ResolutionProof.Step) : Option NamedState := do
  let p ← st.blocks[s.pos]?
  let n ← st.blocks[s.neg]?
  if ResolutionProof.valid s.pivot p.clause n.clause then
    some (namedExtend start st s.pivot p n)
  else none

def namedRun (start : Nat) : NamedState → List ResolutionProof.Step → Option NamedState
  | st,[] => some st
  | st,s::ss => (namedStep start st s).bind fun t => namedRun start t ss

def compileNamed (start : Nat) (f : Formula) (ss : List ResolutionProof.Step) : Option NamedState :=
  namedRun start (namedInit start f) ss

theorem named_init_formula (start : Nat) (f : Formula) :
    (namedInit start f).formula=f := allocated_clauses start f

theorem named_extend_formula (start : Nat) (st : NamedState) (x : Nat) (p n : ClauseBlock) :
    (namedExtend start st x p n).formula=st.formula++[resolve x p.clause n.clause] := by
  simp [NamedState.formula,namedExtend,resultBlock]

theorem named_step_spec {start : Nat} {st t : NamedState} {s : ResolutionProof.Step}
    (h : namedStep start st s=some t) :
    ∃ p n, st.blocks[s.pos]?=some p ∧ st.blocks[s.neg]?=some n ∧
      ResolutionProof.valid s.pivot p.clause n.clause=true ∧
      t=namedExtend start st s.pivot p n := by
  unfold namedStep at h
  cases ep : st.blocks[s.pos]? with
  | none => simp [ep] at h
  | some p =>
    cases en : st.blocks[s.neg]? with
    | none => simp [ep,en] at h
    | some n =>
      cases ev : ResolutionProof.valid s.pivot p.clause n.clause
      · simp [ep,en,ev] at h
      · exact ⟨p,n,rfl,rfl,ev,by simpa [ep,en,ev] using h.symm⟩

theorem named_step_commutes (start : Nat) (st : NamedState) (s : ResolutionProof.Step) :
    (namedStep start st s).map NamedState.formula=ResolutionProof.step st.formula s := by
  unfold namedStep ResolutionProof.step NamedState.formula
  cases ep : st.blocks[s.pos]? with
  | none => simp [ep]
  | some p =>
    cases en : st.blocks[s.neg]? with
    | none => simp [ep,en]
    | some n =>
      cases ev : ResolutionProof.valid s.pivot p.clause n.clause
      · simp [ep,en,ev]
      · simp [ep,en,ev,namedExtend,resultBlock]

theorem named_run_commutes (start : Nat) (st : NamedState) (ss : List ResolutionProof.Step) :
    (namedRun start st ss).map NamedState.formula=ResolutionProof.run st.formula ss := by
  induction ss generalizing st with
  | nil => rfl
  | cons s ss ih =>
    have e := named_step_commutes start st s
    simp only [namedRun,ResolutionProof.run]
    cases r : namedStep start st s with
    | none => simp [r] at e; simp [←e]
    | some t =>
      simp [r] at e
      simp [←e,ih]

theorem compile_named_commutes (start : Nat) (f : Formula) (ss : List ResolutionProof.Step) :
    (compileNamed start f ss).map NamedState.formula=ResolutionProof.run f ss := by
  rw [compileNamed,named_run_commutes,named_init_formula]

theorem named_run_prefix {start : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    (h : namedRun start st ss=some t) :
    ∃ tail,t.gates=st.gates++tail := by
  induction ss generalizing st with
  | nil => simp [namedRun] at h; subst t; exact ⟨[],by simp⟩
  | cons s ss ih =>
    simp only [namedRun] at h
    cases r : namedStep start st s with
    | none => simp [r] at h
    | some u =>
      have run : namedRun start u ss=some t := by simpa [r] using h
      obtain ⟨p,n,_,_,_,rfl⟩ := named_step_spec r
      obtain ⟨tail,e⟩ := ih run
      rw [e]
      exact ⟨stepGates (st.next start) s.pivot p.clause n.clause++tail,by simp [namedExtend,List.append_assoc]⟩

theorem named_run_length {start : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    (h : namedRun start st ss=some t) : t.blocks.length=st.blocks.length+ss.length := by
  induction ss generalizing st with
  | nil => simp [namedRun] at h; subst t; simp
  | cons s ss ih =>
    simp only [namedRun] at h
    cases r : namedStep start st s with
    | none => simp [r] at h
    | some u =>
      have run : namedRun start u ss=some t := by simpa [r] using h
      obtain ⟨p,n,_,_,_,rfl⟩ := named_step_spec r
      have len := ih run
      simp [namedExtend] at len ⊢
      omega

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
