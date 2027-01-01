import PvsNP.BooleanPCResolutionCompileInvariant

/-! Simulate a complete numbered proof at one final ambient
dimension. Earlier derived rows are reused as premises of the
next local derivation; the final extension supplies every actual
gate definition and does not assume derived clauses as axioms. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open VariableElimination (strip resolve)

def NamedState.ZeroDerived (m : Nat) (inputs : List Poly) (st : NamedState) : Prop :=
  ∀ b∈st.blocks,Derivable m 3 inputs (bitEquation m b.wire false)

def NamedState.GatesDerived (m start : Nat) (inputs : List Poly) (st : NamedState) : Prop :=
  ∀ q∈gateEquations m start st.gates,Derivable m 3 inputs q

theorem named_init_zero {m start : Nat} {f : Formula} {inputs : List Poly}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (bound : (namedInit start f).next start≤m)
    (gates : (namedInit start f).GatesDerived m start inputs)
    (orig : ∀ q∈polynomialInputs m f,Derivable m 3 inputs q) :
    (namedInit start f).ZeroDerived m inputs := by
  intro b hb
  have cb : b.clause∈f := by
    rw [←named_init_formula start f]
    exact List.mem_map.mpr ⟨b,hb,rfl⟩
  have valid := named_init_valid bd
  have bw := Nat.lt_of_lt_of_le (valid.wireBound b hb) bound
  have sn : start≤m := Nat.le_trans (Nat.le_add_right _ _) bound
  have chain : ClauseDerived m inputs b.start b.clause :=
    fun q hq => gates q (valid.gateSubset m b hb q hq)
  exact admitted_clause_wire_zero (width b.clause cb) bw
    (fun l hl => Nat.lt_of_lt_of_le (bd b.clause cb l hl) sn) chain
    (orig _ (List.mem_map.mpr ⟨b.clause,cb,rfl⟩))

theorem gates_derived_prefix {m start : Nat} {inputs : List Poly} {st t : NamedState}
    (preEq : ∃ tail,t.gates=st.gates++tail)
    (h : t.GatesDerived m start inputs) : st.GatesDerived m start inputs := by
  obtain ⟨tail,e⟩ := preEq
  intro q hq
  apply h
  rw [e,gate_equations_append]
  exact List.mem_append_left _ hq

theorem prefix_next_le {start : Nat} {st t : NamedState}
    (preEq : ∃ tail,t.gates=st.gates++tail) : st.next start≤t.next start := by
  obtain ⟨tail,e⟩ := preEq
  simp [NamedState.next,e]

theorem named_extend_zero {m start x : Nat} {st : NamedState} {p n : ClauseBlock}
    {inputs : List Poly} (h : st.Valid start)
    (hp : p∈st.blocks) (hn : n∈st.blocks)
    (valid : ResolutionProof.valid x p.clause n.clause=true)
    (bound : (namedExtend start st x p n).next start≤m)
    (gates : (namedExtend start st x p n).GatesDerived m start inputs)
    (prior : st.ZeroDerived m inputs) :
    (namedExtend start st x p n).ZeroDerived m inputs := by
  let fresh := st.next start
  let a := stripLeftBlock fresh x p.clause
  let b := stripRightBlock fresh x p.clause n.clause
  let r := resultBlock fresh x p.clause n.clause
  have endBound : fresh+(stepGates fresh x p.clause n.clause).length≤m := by
    simpa [NamedState.next,namedExtend,fresh,Nat.add_assoc] using bound
  have freshBound : fresh+2≤m := by
    have z : 2≤(stepGates fresh x p.clause n.clause).length := by simp [stepGates]
    omega
  have baseBound : start≤fresh := Nat.le_add_right _ _
  have pb := named_block_bounded h hp
  have nb := named_block_bounded h hn
  have hx : x<m := Nat.lt_of_lt_of_le (valid_pivot_bounded pb valid) (by omega)
  have pWire : p.wire<m := Nat.lt_of_lt_of_le (h.wireBound p hp) (by omega)
  have nWire : n.wire<m := Nat.lt_of_lt_of_le (h.wireBound n hn) (by omega)
  have localBound (c : ClauseBlock)
      (hc : c∈[a,b,r]) : c.wire<m := by
    exact Nat.lt_of_lt_of_le (step_block_bounds (by simpa [a,b,r] using hc)) endBound
  have localGates : ∀ q∈gateEquations m fresh (stepGates fresh x p.clause n.clause),
      Derivable m 3 inputs q := by
    intro q hq
    apply gates
    rw [step_gates_prefix]
    exact List.mem_append_right _ hq
  have oldGates : st.GatesDerived m start inputs :=
    gates_derived_prefix ⟨_,rfl⟩ gates
  have oldChain (c : ClauseBlock) (hc : c∈st.blocks) : ClauseDerived m inputs c.start c.clause :=
    fun q hq => oldGates q (h.gateSubset m c hc q hq)
  have localChain (c : ClauseBlock) (hc : c∈[a,b,r]) : ClauseDerived m inputs c.start c.clause :=
    fun q hq => localGates q (step_block_subset (by simpa [a,b,r] using hc) q hq)
  have pf := localGates _ (left_factor_member m fresh x p.clause n.clause)
  have nf := localGates _ (right_factor_member m fresh x p.clause n.clause)
  have aWire := localBound a (by simp)
  have bWire := localBound b (by simp)
  have rWire := localBound r (by simp)
  have pa : ClauseDerived m inputs a.start (strip x p.clause) := localChain a (by simp)
  have pc : ClauseDerived m inputs b.start (strip x n.clause) := localChain b (by simp)
  have pr : ClauseDerived m inputs r.start (resolve x p.clause n.clause) := localChain r (by simp)
  have result : Derivable m 3 inputs (bitEquation m r.wire false) := by
    exact resolve_named_clauses (pStart := p.start) (nStart := n.start)
      (aStart := a.start) (bStart := b.start) (rStart := r.start) valid hx
      (by omega : fresh<m) (by omega : fresh+1<m) pWire nWire aWire bWire rWire
      (fun l hl => Nat.lt_of_lt_of_le (pb l hl) (by omega))
      (fun l hl => Nat.lt_of_lt_of_le (nb l hl) (by omega)) pf nf
      (oldChain p hp) (oldChain n hn) pa pc pr (prior p hp) (prior n hn)
  intro c hc
  rcases List.mem_append.mp hc with old|new
  · exact prior c old
  · have eq : c=r := by simpa [namedExtend,r,fresh] using new
    subst c
    exact result

theorem named_step_zero {m start : Nat} {st t : NamedState} {s : ResolutionProof.Step}
    {inputs : List Poly} (h : st.Valid start)
    (e : namedStep start st s=some t) (bound : t.next start≤m)
    (gates : t.GatesDerived m start inputs)
    (prior : st.ZeroDerived m inputs) : t.ZeroDerived m inputs := by
  obtain ⟨p,n,hp,hn,v,rfl⟩ := named_step_spec e
  exact named_extend_zero h (List.mem_of_getElem? hp) (List.mem_of_getElem? hn) v bound gates prior

theorem named_run_zero {m start : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    {inputs : List Poly} (h : st.Valid start)
    (e : namedRun start st ss=some t) (bound : t.next start≤m)
    (gates : t.GatesDerived m start inputs)
    (prior : st.ZeroDerived m inputs) : t.ZeroDerived m inputs := by
  induction ss generalizing st with
  | nil => simp [namedRun] at e; subst t; exact prior
  | cons s ss ih =>
    simp only [namedRun] at e
    cases r : namedStep start st s with
    | none => simp [r] at e
    | some u =>
      have run : namedRun start u ss=some t := by simpa [r] using e
      have preEq := named_run_prefix run
      have ub := Nat.le_trans (prefix_next_le preEq) bound
      have ug := gates_derived_prefix preEq gates
      exact ih (named_step_valid h r) run (named_step_zero h r ub ug prior)

theorem compile_named_zero {start : Nat} {f : Formula} {ss : List ResolutionProof.Step} {t : NamedState}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (run : compileNamed start f ss=some t) :
    t.ZeroDerived (t.next start) (extensionInputs (t.next start) start f t.gates) := by
  let m := t.next start
  let inputs := extensionInputs m start f t.gates
  have gates : t.GatesDerived m start inputs := by
    intro q hq
    exact .input (List.mem_append_right _ hq)
      (cap_mono (gate_equations_cap _ _ _ q hq) (by decide))
  have sn : start≤m := Nat.le_add_right _ _
  have fb : BooleanPolynomial.Bounded m f :=
    fun c hc l hl => Nat.lt_of_lt_of_le (bd c hc l hl) sn
  have scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤3 := by
    intro c hc
    have le := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
      (fun x hx => List.mem_eraseDups.mp hx)
    exact Nat.le_trans (by simpa [InterfaceTable.clauseScope] using le) (width c hc)
  have cap := polynomial_inputs_cap fb scope
  have orig : ∀ q∈polynomialInputs m f,Derivable m 3 inputs q :=
    fun q hq => .input (List.mem_append_left _ hq) (cap q hq)
  have preEq := named_run_prefix run
  have initBound := prefix_next_le (start := start) preEq
  exact named_run_zero (named_init_valid bd) run (Nat.le_refl _) gates
    (named_init_zero bd width initBound (gates_derived_prefix preEq gates) orig)

theorem compile_named_refutation {start : Nat} {f : Formula} {ss : List ResolutionProof.Step}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (verified : ResolutionProof.verify f ss=true) :
    ∃ t,compileNamed start f ss=some t ∧ t.Valid start ∧
      Derivable (t.next start) 3 (extensionInputs (t.next start) start f t.gates)
        (constant (t.next start) 1) := by
  obtain ⟨g,original,empty⟩ := (ResolutionProof.verify_iff f ss).mp verified
  have commute := compile_named_commutes start f ss
  rw [original] at commute
  cases e : compileNamed start f ss with
  | none => simp [e] at commute
  | some t =>
    have valid := compile_named_valid bd e
    have zeros := compile_named_zero bd width e
    have eq : t.formula=g := by simpa [e] using commute
    have empty' : []∈t.formula := eq.symm ▸ empty
    obtain ⟨b,hb,be⟩ := List.mem_map.mp empty' 
    let m := t.next start
    let inputs := extensionInputs m start f t.gates
    have chain : ClauseDerived m inputs b.start [] := by
      intro q hq
      rw [←be] at hq
      have mem := valid.gateSubset m b hb q hq
      exact .input (List.mem_append_right _ mem) (cap_mono (gate_equations_cap _ _ _ q mem) (by decide))
    have bound := valid.wireBound b hb
    have bw : b.wire=b.start := by simp [ClauseBlock.wire,be,clauseWire]
    have z := zeros b hb
    have bit := empty_clause_wire_bit (m := m) (inputs := inputs) (by omega : b.start<m) chain
    have bit' : Derivable m 3 inputs (bitEquation m b.wire true) := by simpa [bw,clauseWire] using bit
    exact ⟨t,rfl,valid,bit_equations_conflict bound z bit'⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
