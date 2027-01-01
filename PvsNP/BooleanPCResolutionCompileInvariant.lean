import PvsNP.BooleanPCResolutionCompile

/-! Every successful compiler prefix is an ordered, conservative
extension. Each visible clause refers to a genuinely allocated
block; the only newly visible clause is the actual resolvent. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open PvsNP.CircuitCNF (Gate WellFormed)
open VariableElimination (strip resolve has)

theorem bounded_resolve {start x : Nat} {p n : Clause}
    (pb : ∀ l∈p,l.index<start) (nb : ∀ l∈n,l.index<start) :
    ∀ l∈resolve x p n,l.index<start := by
  intro l hl
  exact (List.mem_append.mp hl).elim (strip_bound pb l) (strip_bound nb l)

theorem valid_pivot_bounded {start x : Nat} {p n : Clause}
    (pb : ∀ l∈p,l.index<start) (valid : ResolutionProof.valid x p n=true) :
    x<start := by
  obtain ⟨l,hl,eq,_⟩ := (VariableElimination.has_exact x true p).mp
    (ResolutionProof.valid_iff x p n |>.mp valid).1
  exact eq ▸ pb l hl

theorem step_clauses_bounded {start x : Nat} {p n : Clause}
    (pb : ∀ l∈p,l.index<start) (nb : ∀ l∈n,l.index<start) :
    BooleanPolynomial.Bounded start (stepClauses x p n) := by
  intro c hc l hl
  simp [stepClauses] at hc
  rcases hc with rfl|rfl|rfl
  · exact strip_bound pb l hl
  · exact strip_bound nb l hl
  · exact bounded_resolve pb nb l hl

theorem step_gates_wf {fresh x : Nat} {p n : Clause}
    (hx : x<fresh) (pb : ∀ l∈p,l.index<fresh) (nb : ∀ l∈n,l.index<fresh) :
    WellFormed fresh (stepGates fresh x p n) := by
  change x<fresh ∧ x<fresh+1 ∧ WellFormed (fresh+2) (packedGates (fresh+2) (stepClauses x p n))
  refine ⟨hx,by omega,packed_wf ?_⟩
  intro c hc l hl
  exact Nat.lt_of_lt_of_le (step_clauses_bounded pb nb c hc l hl) (by omega)

theorem step_block_bounds {fresh x : Nat} {p n : Clause} {b : ClauseBlock}
    (hb : b∈[stripLeftBlock fresh x p,stripRightBlock fresh x p n,resultBlock fresh x p n]) :
    b.wire<fresh+(stepGates fresh x p n).length := by
  rw [←step_blocks_exact] at hb
  have h := (allocated_block_bounds hb).2
  simp [stepGates]
  omega

theorem step_block_subset {m fresh x : Nat} {p n : Clause} {b : ClauseBlock}
    (hb : b∈[stripLeftBlock fresh x p,stripRightBlock fresh x p n,resultBlock fresh x p n]) :
    ∀ q∈gateEquations m b.start (clauseGates b.start b.clause),
      q∈gateEquations m fresh (stepGates fresh x p n) := by
  rw [←step_blocks_exact] at hb
  intro q hq
  unfold stepGates
  rw [gate_equations_append]
  exact List.mem_append_right _ (allocated_gate_subset hb q hq)

theorem left_factor_member (m fresh x : Nat) (p n : Clause) :
    gateEquation m fresh (literalGate ⟨x,true⟩)∈gateEquations m fresh (stepGates fresh x p n) := by
  simp [stepGates,gateEquations]

theorem right_factor_member (m fresh x : Nat) (p n : Clause) :
    gateEquation m (fresh+1) (literalGate ⟨x,false⟩)∈gateEquations m fresh (stepGates fresh x p n) := by
  simp [stepGates,gateEquations]

theorem step_gates_prefix {m start : Nat} {st : NamedState} {x : Nat} {p n : ClauseBlock} :
    gateEquations m start (namedExtend start st x p n).gates=
      gateEquations m start st.gates++
      gateEquations m (st.next start) (stepGates (st.next start) x p.clause n.clause) := by
  simp [namedExtend,gate_equations_append,NamedState.next]

structure NamedState.Valid (start : Nat) (st : NamedState) : Prop where
  wellFormed : WellFormed start st.gates
  bounded : BooleanPolynomial.Bounded start st.formula
  wireBound : ∀ b∈st.blocks,b.wire<st.next start
  gateSubset : ∀ (m : Nat) (b : ClauseBlock), b∈st.blocks →
    ∀ q∈gateEquations m b.start (clauseGates b.start b.clause),q∈gateEquations m start st.gates

theorem named_init_valid {start : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded start f) : (namedInit start f).Valid start := by
  constructor
  · exact packed_wf bd
  · simpa [named_init_formula] using bd
  · intro b hb
    exact (allocated_block_bounds hb).2
  · intro m b hb q hq
    exact allocated_gate_subset hb q hq

theorem named_block_bounded {start : Nat} {st : NamedState} (h : st.Valid start)
    {b : ClauseBlock} (hb : b∈st.blocks) : ∀ l∈b.clause,l.index<start :=
  h.bounded b.clause (List.mem_map.mpr ⟨b,hb,rfl⟩)

theorem named_extend_valid {start x : Nat} {st : NamedState} {p n : ClauseBlock}
    (h : st.Valid start) (hp : p∈st.blocks) (hn : n∈st.blocks)
    (valid : ResolutionProof.valid x p.clause n.clause=true) :
    (namedExtend start st x p n).Valid start := by
  have pb := named_block_bounded h hp
  have nb := named_block_bounded h hn
  have hx := valid_pivot_bounded pb valid
  have fresh : start≤st.next start := Nat.le_add_right _ _
  have wf := step_gates_wf (Nat.lt_of_lt_of_le hx fresh)
    (fun l hl => Nat.lt_of_lt_of_le (pb l hl) fresh)
    (fun l hl => Nat.lt_of_lt_of_le (nb l hl) fresh)
  constructor
  · exact wf_append h.wellFormed wf
  · rw [named_extend_formula]
    intro c hc l hl
    rcases List.mem_append.mp hc with old|new
    · exact h.bounded c old l hl
    · have eq : c=resolve x p.clause n.clause := by simpa using new
      subst c
      exact bounded_resolve pb nb l hl
  · intro b hb
    rcases List.mem_append.mp hb with old|new
    · have z := h.wireBound b old
      simp [NamedState.next,namedExtend] at z ⊢
      omega
    · have eq : b=resultBlock (st.next start) x p.clause n.clause := by simpa using new
      subst b
      have z := step_block_bounds (fresh := st.next start) (x := x) (p := p.clause) (n := n.clause)
        (b := resultBlock (st.next start) x p.clause n.clause) (by simp)
      simpa [NamedState.next,namedExtend,Nat.add_assoc] using z
  · intro m b hb q hq
    rw [step_gates_prefix]
    rcases List.mem_append.mp hb with old|new
    · exact List.mem_append_left _ (h.gateSubset m b old q hq)
    · have eq : b=resultBlock (st.next start) x p.clause n.clause := by simpa using new
      subst b
      exact List.mem_append_right _ (step_block_subset (by simp) q hq)

theorem named_step_valid {start : Nat} {st t : NamedState} {s : ResolutionProof.Step}
    (h : st.Valid start) (e : namedStep start st s=some t) : t.Valid start := by
  obtain ⟨p,n,hp,hn,valid,rfl⟩ := named_step_spec e
  exact named_extend_valid h (List.mem_of_getElem? hp) (List.mem_of_getElem? hn) valid

theorem named_run_valid {start : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    (h : st.Valid start) (run : namedRun start st ss=some t) : t.Valid start := by
  induction ss generalizing st with
  | nil => simp [namedRun] at run; subst t; exact h
  | cons s ss ih =>
    simp only [namedRun] at run
    cases e : namedStep start st s with
    | none => simp [e] at run
    | some u =>
      exact ih (named_step_valid h e) (by simpa [e] using run)

theorem compile_named_valid {start : Nat} {f : Formula} {ss : List ResolutionProof.Step} {t : NamedState}
    (bd : BooleanPolynomial.Bounded start f) (run : compileNamed start f ss=some t) : t.Valid start :=
  named_run_valid (named_init_valid bd) run

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
