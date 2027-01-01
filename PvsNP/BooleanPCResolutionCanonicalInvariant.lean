import PvsNP.BooleanPCResolutionCanonicalCompile

/-! Every normalized compiler step appends genuine definitions,
including the temporary raw row and independently named canonical row. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open PvsNP.CircuitCNF (Gate WellFormed)
open VariableElimination (strip resolve)

theorem normalized_gates_wf {n fresh x : Nat} {p q : Clause}
    (nf : n≤fresh) (hx : x<fresh) (pb : ∀ l∈p,l.index<n) (qb : ∀ l∈q,l.index<n) :
    WellFormed fresh (canonicalStepGates n fresh x p q) := by
  change x<fresh ∧ x<fresh+1 ∧ WellFormed (fresh+2) (packedGates (fresh+2) (canonicalStepClauses n x p q))
  refine ⟨hx,by omega,packed_wf ?_⟩
  intro c hc l hl
  have bd : l.index<n := by
    simp [canonicalStepClauses] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact strip_bound pb l hl
    · exact strip_bound qb l hl
    · exact bounded_resolve pb qb l hl
    · exact canonical_bounded n _ l hl
  omega

theorem normalized_block_bounds {n fresh x : Nat} {p q : Clause} {b : ClauseBlock}
    (hb : b∈[stripLeftBlock fresh x p,stripRightBlock fresh x p q,resultBlock fresh x p q,
      normalizedResultBlock n fresh x p q]) :
    b.wire<fresh+(canonicalStepGates n fresh x p q).length := by
  rw [←normalized_blocks_exact] at hb
  have h := (allocated_block_bounds hb).2
  simp [canonicalStepGates]
  omega

theorem normalized_block_subset {m n fresh x : Nat} {p q : Clause} {b : ClauseBlock}
    (hb : b∈[stripLeftBlock fresh x p,stripRightBlock fresh x p q,resultBlock fresh x p q,
      normalizedResultBlock n fresh x p q]) :
    ∀ z∈gateEquations m b.start (clauseGates b.start b.clause),
      z∈gateEquations m fresh (canonicalStepGates n fresh x p q) := by
  rw [←normalized_blocks_exact] at hb
  intro z hz
  unfold canonicalStepGates
  rw [gate_equations_append]
  exact List.mem_append_right _ (allocated_gate_subset hb z hz)

theorem normalized_gates_prefix {m n : Nat} {st : NamedState} {x : Nat} {p q : ClauseBlock} :
    gateEquations m n (normalizedExtend n st x p q).gates=
      gateEquations m n st.gates++
      gateEquations m (st.next n) (canonicalStepGates n (st.next n) x p.clause q.clause) := by
  simp [normalizedExtend,gate_equations_append,NamedState.next]

theorem normalized_init_valid (n : Nat) (f : Formula) :
    (namedInit n (f.map (canonicalClause n))).Valid n := by
  apply named_init_valid
  intro c hc l hl
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
  exact canonical_bounded n b l hl

theorem normalized_extend_valid {n x : Nat} {st : NamedState} {p q : ClauseBlock}
    (h : st.Valid n) (hp : p∈st.blocks) (hq : q∈st.blocks)
    (valid : ResolutionProof.valid x p.clause q.clause=true) :
    (normalizedExtend n st x p q).Valid n := by
  have pb := named_block_bounded h hp
  have qb := named_block_bounded h hq
  have hx := valid_pivot_bounded pb valid
  have fresh : n≤st.next n := Nat.le_add_right _ _
  have wf := normalized_gates_wf fresh (Nat.lt_of_lt_of_le hx fresh) pb qb
  constructor
  · exact wf_append h.wellFormed wf
  · intro c hc l hl
    simp only [NamedState.formula,normalizedExtend,List.map_append,List.map_cons,List.map_nil,
      List.mem_append,List.mem_singleton] at hc
    rcases hc with old|new
    · exact h.bounded c old l hl
    · subst c
      exact canonical_bounded n _ l hl
  · intro b hb
    rcases List.mem_append.mp hb with old|new
    · have z := h.wireBound b old
      simp [NamedState.next,normalizedExtend] at z ⊢
      omega
    · have eq : b=normalizedResultBlock n (st.next n) x p.clause q.clause := by simpa using new
      subst b
      have z := normalized_block_bounds (n := n) (fresh := st.next n) (x := x)
        (p := p.clause) (q := q.clause) (b := normalizedResultBlock n (st.next n) x p.clause q.clause) (by simp)
      simpa [NamedState.next,normalizedExtend,Nat.add_assoc] using z
  · intro m b hb z hz
    rw [normalized_gates_prefix]
    rcases List.mem_append.mp hb with old|new
    · exact List.mem_append_left _ (h.gateSubset m b old z hz)
    · have eq : b=normalizedResultBlock n (st.next n) x p.clause q.clause := by simpa using new
      subst b
      exact List.mem_append_right _ (normalized_block_subset (by simp) z hz)

theorem normalized_step_valid {n : Nat} {st t : NamedState} {s : ResolutionProof.Step}
    (h : st.Valid n) (e : normalizedStep n st s=some t) : t.Valid n := by
  obtain ⟨p,q,hp,hq,valid,rfl⟩ := normalized_step_spec e
  exact normalized_extend_valid h (List.mem_of_getElem? hp) (List.mem_of_getElem? hq) valid

theorem normalized_run_valid {n : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    (h : st.Valid n) (run : normalizedRun n st ss=some t) : t.Valid n := by
  induction ss generalizing st with
  | nil => simp [normalizedRun] at run; subst t; exact h
  | cons s ss ih =>
    simp only [normalizedRun] at run
    cases e : normalizedStep n st s with
    | none => simp [e] at run
    | some u => exact ih (normalized_step_valid h e) (by simpa [e] using run)

theorem compile_normalized_valid {n : Nat} {f : Formula} {ss : List ResolutionProof.Step} {t : NamedState}
    (run : compileNormalized n f ss=some t) : t.Valid n :=
  normalized_run_valid (normalized_init_valid n f) run

theorem normalized_run_prefix {n : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    (run : normalizedRun n st ss=some t) : ∃ tail,t.gates=st.gates++tail := by
  induction ss generalizing st with
  | nil =>
    simp [normalizedRun] at run
    subst t
    exact ⟨[],by simp⟩
  | cons s ss ih =>
    simp only [normalizedRun] at run
    cases e : normalizedStep n st s with
    | none => simp [e] at run
    | some u =>
      obtain ⟨p,q,_,_,_,rfl⟩ := normalized_step_spec e
      obtain ⟨tail,ht⟩ := ih (by simpa [e] using run)
      exact ⟨canonicalStepGates n (st.next n) s.pivot p.clause q.clause++tail,by rw [ht]; simp [normalizedExtend,List.append_assoc]⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
