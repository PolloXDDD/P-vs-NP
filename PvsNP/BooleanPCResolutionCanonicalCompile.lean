import PvsNP.BooleanPCResolutionCanonical

/-! A bounded-row numbered compiler. Temporary raw rows are allocated
for one inference, but only their canonical representatives are visible
to subsequent instructions. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open VariableElimination (strip resolve)

def normalizedResultBlock (n fresh x : Nat) (p q : Clause) : ClauseBlock :=
  ⟨(resultBlock fresh x p q).wire+1,canonicalClause n (resolve x p q)⟩

theorem normalized_blocks_exact (n fresh x : Nat) (p q : Clause) :
    allocateClauses (fresh+2) (canonicalStepClauses n x p q)=
      [stripLeftBlock fresh x p,stripRightBlock fresh x p q,resultBlock fresh x p q,
        normalizedResultBlock n fresh x p q] := rfl

def normalizedExtend (n : Nat) (st : NamedState) (x : Nat) (p q : ClauseBlock) : NamedState :=
  ⟨st.gates++canonicalStepGates n (st.next n) x p.clause q.clause,
    st.blocks++[normalizedResultBlock n (st.next n) x p.clause q.clause]⟩

def normalizedStep (n : Nat) (st : NamedState) (s : ResolutionProof.Step) : Option NamedState := do
  let p ← st.blocks[s.pos]?
  let q ← st.blocks[s.neg]?
  if ResolutionProof.valid s.pivot p.clause q.clause then
    some (normalizedExtend n st s.pivot p q)
  else none

def normalizedRun (n : Nat) : NamedState → List ResolutionProof.Step → Option NamedState
  | st,[] => some st
  | st,s::ss => (normalizedStep n st s).bind fun t => normalizedRun n t ss

def compileNormalized (n : Nat) (f : Formula) (ss : List ResolutionProof.Step) : Option NamedState :=
  normalizedRun n (namedInit n (f.map (canonicalClause n))) ss

theorem normalized_step_spec {n : Nat} {st t : NamedState} {s : ResolutionProof.Step}
    (h : normalizedStep n st s=some t) :
    ∃ p q, st.blocks[s.pos]?=some p ∧ st.blocks[s.neg]?=some q ∧
      ResolutionProof.valid s.pivot p.clause q.clause=true ∧
      t=normalizedExtend n st s.pivot p q := by
  unfold normalizedStep at h
  cases ep : st.blocks[s.pos]? with
  | none => simp [ep] at h
  | some p =>
    cases eq : st.blocks[s.neg]? with
    | none => simp [ep,eq] at h
    | some q =>
      cases ev : ResolutionProof.valid s.pivot p.clause q.clause
      · simp [ep,eq,ev] at h
      · exact ⟨p,q,rfl,rfl,ev,by simpa [ep,eq,ev] using h.symm⟩

theorem normalized_step_commutes (n : Nat) (st : NamedState) (s : ResolutionProof.Step) :
    (normalizedStep n st s).map NamedState.formula=canonicalStep n st.formula s := by
  unfold normalizedStep canonicalStep NamedState.formula
  cases ep : st.blocks[s.pos]? with
  | none => simp [ep]
  | some p =>
    cases eq : st.blocks[s.neg]? with
    | none => simp [ep,eq]
    | some q =>
      cases ev : ResolutionProof.valid s.pivot p.clause q.clause <;>
        simp [ep,eq,ev,normalizedExtend,normalizedResultBlock]

theorem normalized_run_commutes (n : Nat) (st : NamedState) (ss : List ResolutionProof.Step) :
    (normalizedRun n st ss).map NamedState.formula=canonicalRun n st.formula ss := by
  induction ss generalizing st with
  | nil => rfl
  | cons s ss ih =>
    have e := normalized_step_commutes n st s
    simp only [normalizedRun,canonicalRun]
    cases r : normalizedStep n st s with
    | none => simp [r] at e; simp [←e]
    | some t =>
      simp [r] at e
      simp [←e,ih]

theorem compile_normalized_commutes {n : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (ss : List ResolutionProof.Step) :
    (compileNormalized n f ss).map NamedState.formula=
      (ResolutionProof.run f ss).map (List.map (canonicalClause n)) := by
  rw [compileNormalized,normalized_run_commutes,named_init_formula,canonical_run_exact bd]

def NamedState.RowsBounded (n : Nat) (st : NamedState) : Prop :=
  ∀ b∈st.blocks,b.clause.length≤2*n

theorem normalized_init_rows (n : Nat) (f : Formula) :
    (namedInit n (f.map (canonicalClause n))).RowsBounded n := by
  intro b hb
  have mem : b.clause∈(namedInit n (f.map (canonicalClause n))).formula :=
    List.mem_map.mpr ⟨b,hb,rfl⟩
  rw [named_init_formula] at mem
  obtain ⟨c,_,e⟩ := List.mem_map.mp mem
  rw [←e]
  exact canonical_length n c

theorem normalized_extend_rows {n : Nat} {st : NamedState} {x : Nat} {p q : ClauseBlock}
    (h : st.RowsBounded n) : (normalizedExtend n st x p q).RowsBounded n := by
  intro b hb
  simp only [normalizedExtend,List.mem_append,List.mem_singleton] at hb
  rcases hb with mem|rfl
  · exact h b mem
  · exact canonical_length _ _

theorem normalized_run_bound {n : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    (rows : st.RowsBounded n) (h : normalizedRun n st ss=some t) :
    t.RowsBounded n ∧ t.gates.length≤st.gates.length+(6+20*n)*ss.length := by
  induction ss generalizing st with
  | nil =>
    simp [normalizedRun] at h
    subst t
    exact ⟨rows,by simp⟩
  | cons s ss ih =>
    simp only [normalizedRun] at h
    cases e : normalizedStep n st s with
    | none => simp [e] at h
    | some u =>
      simp only [e,Option.bind_some] at h
      obtain ⟨p,q,ep,eq,_,rfl⟩ := normalized_step_spec e
      obtain ⟨out,bound⟩ := ih (normalized_extend_rows rows) h
      refine ⟨out,?_⟩
      have cost := canonical_step_gate_bound (fresh := st.next n) (x := s.pivot)
        (rows p (List.mem_of_getElem? ep)) (rows q (List.mem_of_getElem? eq))
      simp only [normalizedExtend,List.length_append] at bound
      simp only [List.length_cons,Nat.mul_succ]
      omega

theorem normalized_init_gate_bound (n : Nat) (f : Formula) :
    (namedInit n (f.map (canonicalClause n))).gates.length≤(1+4*n)*f.length := by
  change (packedGates n (f.map (canonicalClause n))).length≤_
  rw [packed_gates_length,List.length_map]
  have b : literalCount (f.map (canonicalClause n))≤(2*n)*f.length := by
    induction f with
    | nil => simp [literalCount]
    | cons c cs ih =>
      have h := canonical_length n c
      simp only [List.map_cons,literalCount,List.flatten_cons,List.length_append,
        List.length_cons,Nat.mul_succ] at *
      omega
  rw [Nat.add_mul,Nat.one_mul]
  have eq : 4*n*f.length=2*(2*n*f.length) := by
    change (2*2)*n*f.length=2*(2*n*f.length)
    simp only [Nat.mul_assoc]
  omega

/-- A genuinely bounded gate count in numbered instructions, independent
of the multiplicities in the expanded resolution rows. -/
theorem compile_normalized_gate_bound {n : Nat} {f : Formula} {ss : List ResolutionProof.Step}
    {t : NamedState} (h : compileNormalized n f ss=some t) :
    t.RowsBounded n ∧ t.gates.length≤(1+4*n)*f.length+(6+20*n)*ss.length := by
  obtain ⟨rows,b⟩ := normalized_run_bound (normalized_init_rows n f) h
  exact ⟨rows,Nat.le_trans b (Nat.add_le_add_right (normalized_init_gate_bound n f) _)⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
