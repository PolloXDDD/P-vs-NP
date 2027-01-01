import PvsNP.BooleanPCResolutionCanonicalInvariant
import PvsNP.BooleanPCResolutionCompileSim
import PvsNP.ResolutionMask

/-! Compose all bounded-row inferences at one final dimension. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open VariableElimination (strip resolve)

theorem normalized_extend_zero {m start x : Nat} {st : NamedState} {p n : ClauseBlock}
    {inputs : List Poly} (h : st.Valid start)
    (hp : p∈st.blocks) (hn : n∈st.blocks)
    (valid : ResolutionProof.valid x p.clause n.clause=true)
    (bound : (normalizedExtend start st x p n).next start≤m)
    (gates : (normalizedExtend start st x p n).GatesDerived m start inputs)
    (prior : st.ZeroDerived m inputs) :
    (normalizedExtend start st x p n).ZeroDerived m inputs := by
  let fresh := st.next start
  let a := stripLeftBlock fresh x p.clause
  let b := stripRightBlock fresh x p.clause n.clause
  let r := resultBlock fresh x p.clause n.clause
  let c := normalizedResultBlock start fresh x p.clause n.clause
  have endBound : fresh+(canonicalStepGates start fresh x p.clause n.clause).length≤m := by
    simpa [NamedState.next,normalizedExtend,fresh,Nat.add_assoc] using bound
  have freshBound : fresh+2≤m := by
    have z : 2≤(canonicalStepGates start fresh x p.clause n.clause).length := by simp [canonicalStepGates]
    omega
  have baseBound : start≤fresh := Nat.le_add_right _ _
  have pb := named_block_bounded h hp
  have nb := named_block_bounded h hn
  have hx : x<m := Nat.lt_of_lt_of_le (valid_pivot_bounded pb valid) (by omega)
  have pWire : p.wire<m := Nat.lt_of_lt_of_le (h.wireBound p hp) (by omega)
  have nWire : n.wire<m := Nat.lt_of_lt_of_le (h.wireBound n hn) (by omega)
  have localBound (d : ClauseBlock)
      (hc : d∈[a,b,r,c]) : d.wire<m := by
    exact Nat.lt_of_lt_of_le (normalized_block_bounds (by simpa [a,b,r,c] using hc)) endBound
  have localGates : ∀ q∈gateEquations m fresh (canonicalStepGates start fresh x p.clause n.clause),
      Derivable m 3 inputs q := by
    intro q hq
    apply gates
    rw [normalized_gates_prefix]
    exact List.mem_append_right _ hq
  have oldGates : st.GatesDerived m start inputs :=
    gates_derived_prefix ⟨_,rfl⟩ gates
  have oldChain (c : ClauseBlock) (hc : c∈st.blocks) : ClauseDerived m inputs c.start c.clause :=
    fun q hq => oldGates q (h.gateSubset m c hc q hq)
  have localChain (d : ClauseBlock) (hc : d∈[a,b,r,c]) : ClauseDerived m inputs d.start d.clause :=
    fun q hq => localGates q (normalized_block_subset (by simpa [a,b,r,c] using hc) q hq)
  have pf : Derivable m 3 inputs (gateEquation m fresh (literalGate ⟨x,true⟩)) :=
    localGates _ (by simp [canonicalStepGates,gateEquations])
  have nf : Derivable m 3 inputs (gateEquation m (fresh+1) (literalGate ⟨x,false⟩)) :=
    localGates _ (by simp [canonicalStepGates,gateEquations])
  have aWire := localBound a (by simp)
  have bWire := localBound b (by simp)
  have rWire := localBound r (by simp)
  have pa : ClauseDerived m inputs a.start (strip x p.clause) := localChain a (by simp)
  have pc : ClauseDerived m inputs b.start (strip x n.clause) := localChain b (by simp)
  have pr : ClauseDerived m inputs r.start (resolve x p.clause n.clause) := localChain r (by simp)
  have cc : ClauseDerived m inputs c.start (canonicalClause start (resolve x p.clause n.clause)) :=
    localChain c (by simp)
  have cWire := localBound c (by simp)
  have result : Derivable m 3 inputs (bitEquation m c.wire false) := by
    exact resolve_canonical_clauses (pStart := p.start) (nStart := n.start)
      (aStart := a.start) (bStart := b.start) (rStart := r.start) (cStart := c.start)
      (by omega : start≤m) valid hx
      (by omega : fresh<m) (by omega : fresh+1<m) pWire nWire aWire bWire rWire cWire
      pb nb pf nf (oldChain p hp) (oldChain n hn) pa pc pr cc (prior p hp) (prior n hn)
  intro d hd
  rcases List.mem_append.mp hd with old|new
  · exact prior d old
  · have eq : d=c := by simpa [normalizedExtend,c,fresh] using new
    subst d
    exact result

theorem normalized_step_zero {m start : Nat} {st t : NamedState} {s : ResolutionProof.Step}
    {inputs : List Poly} (h : st.Valid start)
    (e : normalizedStep start st s=some t) (bound : t.next start≤m)
    (gates : t.GatesDerived m start inputs)
    (prior : st.ZeroDerived m inputs) : t.ZeroDerived m inputs := by
  obtain ⟨p,n,hp,hn,v,rfl⟩ := normalized_step_spec e
  exact normalized_extend_zero h (List.mem_of_getElem? hp) (List.mem_of_getElem? hn) v bound gates prior

theorem normalized_run_zero {m start : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    {inputs : List Poly} (h : st.Valid start)
    (e : normalizedRun start st ss=some t) (bound : t.next start≤m)
    (gates : t.GatesDerived m start inputs)
    (prior : st.ZeroDerived m inputs) : t.ZeroDerived m inputs := by
  induction ss generalizing st with
  | nil => simp [normalizedRun] at e; subst t; exact prior
  | cons s ss ih =>
    simp only [normalizedRun] at e
    cases r : normalizedStep start st s with
    | none => simp [r] at e
    | some u =>
      have run : normalizedRun start u ss=some t := by simpa [r] using e
      have preEq := normalized_run_prefix run
      have ub := Nat.le_trans (prefix_next_le preEq) bound
      have ug := gates_derived_prefix preEq gates
      exact ih (normalized_step_valid h r) run (normalized_step_zero h r ub ug prior)


theorem canonical_clause_sat {n : Nat} {c : Clause} (bd : ∀ l∈c,l.index<n) (a : Bits) :
    clauseSat a (canonicalClause n c)=clauseSat a c := by
  apply Bool.eq_iff_iff.mpr
  simp only [clauseSat,List.any_eq_true]
  constructor
  · rintro ⟨l,hl,h⟩
    exact ⟨l,(canonical_exact bd l).mpr hl,h⟩
  · rintro ⟨l,hl,h⟩
    exact ⟨l,(canonical_exact bd l).mp hl,h⟩

theorem canonical_polynomial_equiv {m n : Nat} {c : Clause}
    (nm : n≤m) (bd : ∀ l∈c,l.index<n) :
    Equivalent m (reduce (clauseFalse m c)) (reduce (clauseFalse m (canonicalClause n c))) := by
  intro a al
  rw [odd_reduce,odd_reduce]
  have p := eval_clause_false a c (fun l hl => by rw [al]; exact Nat.lt_of_lt_of_le (bd l hl) nm)
  have q := eval_clause_false a (canonicalClause n c)
    (fun l hl => by rw [al]; exact Nat.lt_of_lt_of_le (canonical_bounded n c l hl) nm)
  simp only [al] at p q
  rw [p,q,canonical_clause_sat bd]

theorem compile_normalized_zero {start : Nat} {f : Formula} {ss : List ResolutionProof.Step} {t : NamedState}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (run : compileNormalized start f ss=some t) :
    t.ZeroDerived (t.next start) (extensionInputs (t.next start) start f t.gates) := by
  let m := t.next start
  let inputs := extensionInputs m start f t.gates
  let canon := f.map (canonicalClause start)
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
  have cwidth : ∀ c∈canon,c.length≤3 := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact Nat.le_trans (canonical_length_input start a) (width a ha)
  have cb : BooleanPolynomial.Bounded start canon := by
    intro c hc l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    exact canonical_bounded start a l hl
  have cscope : ∀ c∈canon,(InterfaceTable.clauseScope c).length≤3 := by
    intro c hc
    have le := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
      (fun x hx => List.mem_eraseDups.mp hx)
    exact Nat.le_trans (by simpa [InterfaceTable.clauseScope] using le) (cwidth c hc)
  have ccap := polynomial_inputs_cap
    (show BooleanPolynomial.Bounded m canon from fun c hc l hl => Nat.lt_of_lt_of_le (cb c hc l hl) sn)
    cscope
  have corig : ∀ q∈polynomialInputs m canon,Derivable m 3 inputs q := by
    intro q hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact Derivable.equiv (orig _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) (ccap _ hq)
      (canonical_polynomial_equiv sn (bd a ha))
  have preEq := normalized_run_prefix run
  have initBound := prefix_next_le (start := start) preEq
  exact normalized_run_zero (normalized_init_valid start f) run (Nat.le_refl _) gates
    (named_init_zero cb cwidth initBound (gates_derived_prefix preEq gates) corig)

theorem compile_normalized_refutation {start : Nat} {f : Formula} {ss : List ResolutionProof.Step}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (verified : ResolutionProof.verify f ss=true) :
    ∃ t,compileNormalized start f ss=some t ∧ t.Valid start ∧
      Derivable (t.next start) 3 (extensionInputs (t.next start) start f t.gates)
        (constant (t.next start) 1) := by
  obtain ⟨g,original,empty⟩ := (ResolutionProof.verify_iff f ss).mp verified
  have commute := compile_normalized_commutes bd ss
  rw [original] at commute
  cases e : compileNormalized start f ss with
  | none => simp [e] at commute
  | some t =>
    have valid := compile_normalized_valid e
    have zeros := compile_normalized_zero bd width e
    have eq : t.formula=g.map (canonicalClause start) := by simpa [e] using commute
    have ce : canonicalClause start []=[] := by simp [canonicalClause]
    have empty' : []∈t.formula := by rw [eq,←ce]; exact List.mem_map.mpr ⟨[],empty,rfl⟩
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
