import PvsNP.BooleanPCResolutionCompileSim

/-! Resource accounting for the conversion. The source size
counts explicitly written resolution rows, including every
literal occurrence, rather than assuming repetitions vanish. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open VariableElimination (strip resolve)

theorem literal_count_append (f g : Formula) :
    literalCount (f++g)=literalCount f+literalCount g := by
  simp [literalCount,List.flatten_append]

theorem step_clauses_literal_count (x : Nat) (p n : Clause) :
    literalCount (stepClauses x p n)=2*(resolve x p n).length := by
  simp [stepClauses,literalCount,resolve,List.length_append]
  omega

theorem step_gates_exact_length (fresh x : Nat) (p n : Clause) :
    (stepGates fresh x p n).length=5+4*(resolve x p n).length := by
  rw [stepGates,List.length_append,packed_gates_length,step_clauses_literal_count]
  simp [stepClauses]
  omega

def namedMeasure (f : Formula) : Nat := 5*f.length+4*literalCount f

theorem named_init_size (start : Nat) (f : Formula) :
    (namedInit start f).gates.length≤namedMeasure (namedInit start f).formula := by
  rw [named_init_formula]
  change (packedGates start f).length≤namedMeasure f
  rw [packed_gates_length]
  unfold namedMeasure
  omega

theorem named_extend_size {start x : Nat} {st : NamedState} {p n : ClauseBlock}
    (h : st.gates.length≤namedMeasure st.formula) :
    (namedExtend start st x p n).gates.length≤namedMeasure (namedExtend start st x p n).formula := by
  rw [named_extend_formula]
  change (st.gates++stepGates (st.next start) x p.clause n.clause).length≤_
  rw [List.length_append,step_gates_exact_length]
  unfold namedMeasure at h ⊢
  rw [List.length_append,literal_count_append]
  simp [literalCount] at h ⊢
  omega

theorem named_run_size {start : Nat} {st t : NamedState} {ss : List ResolutionProof.Step}
    (h : st.gates.length≤namedMeasure st.formula) (run : namedRun start st ss=some t) :
    t.gates.length≤namedMeasure t.formula := by
  induction ss generalizing st with
  | nil => simp [namedRun] at run; subst t; exact h
  | cons s ss ih =>
    simp only [namedRun] at run
    cases e : namedStep start st s with
    | none => simp [e] at run
    | some u =>
      have rest : namedRun start u ss=some t := by simpa [e] using run
      obtain ⟨p,n,_,_,_,eq⟩ := named_step_spec e
      apply ih _ rest
      rw [eq]
      exact named_extend_size h

theorem compile_named_size {start : Nat} {f : Formula} {ss : List ResolutionProof.Step} {t : NamedState}
    (run : compileNamed start f ss=some t) : t.gates.length≤namedMeasure t.formula :=
  named_run_size (named_init_size start f) run

theorem compile_named_export {start : Nat} {f : Formula} {ss : List ResolutionProof.Step}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (verified : ResolutionProof.verify f ss=true) :
    ∃ t,compileNamed start f ss=some t ∧ t.Valid start ∧
      ∃ proof,exportProof (t.next start) 3 (f++PvsNP.CircuitCNF.constraints start t.gates)=some proof ∧
        Calculus.verify (t.next start) 3 (f++PvsNP.CircuitCNF.constraints start t.gates) proof=true := by
  obtain ⟨t,run,valid,ref⟩ := compile_named_refutation bd width verified
  have scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤3 := by
    intro c hc
    have le := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
      (fun x hx => List.mem_eraseDups.mp hx)
    exact Nat.le_trans (by simpa [InterfaceTable.clauseScope] using le) (width c hc)
  obtain ⟨proof,ex,ok⟩ := extension_refutation_export bd valid.wellFormed
    (Nat.le_refl _) (by decide) scope ref
  exact ⟨t,run,valid,proof,ex,ok⟩

/-- A complete structural polynomial-size simulation of an explicit
regular resolution trace on width-three inputs. Its auxiliary
clauses and every stored polynomial row are bounded in terms of
the explicit source formula/derived-row total. -/
theorem compile_named_polynomial {start : Nat} {f : Formula} {ss : List ResolutionProof.Step}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (verified : ResolutionProof.verify f ss=true) :
    ∃ t,compileNamed start f ss=some t ∧ t.Valid start ∧
      t.gates.length≤namedMeasure t.formula ∧
      (let F := f++PvsNP.CircuitCNF.constraints start t.gates
       let m := t.next start
       let B := (m+1)^3
       let T := (B+1)*(B+3)
       ∃ proof rows,Calculus.verify m 3 F proof=true ∧ replay m 3 F proof []=some rows ∧
         proof.length≤T ∧ sparseSize rows≤B*T ∧
         (rowsCode rows).length≤((m+1)*B+1)*T) := by
  obtain ⟨t,run,valid,proof,ex,ok⟩ := compile_named_export bd width verified
  let m := t.next start
  let B := (m+1)^3
  let T := (B+1)*(B+3)
  let F := f++PvsNP.CircuitCNF.constraints start t.gates
  have size := export_size ex
  have b := basis_count m 3
  have len : proof.length≤T := Nat.le_trans size
    (Nat.mul_le_mul (Nat.add_le_add_right b 1) (Nat.add_le_add_right b 3))
  obtain ⟨rows,replayRun,trace⟩ := checked_refuting_trace ok
  have rl : rows.length=proof.length := by simpa using replay_length_exact replayRun
  have sparse : sparseSize rows≤B*T := Nat.le_trans (sparse_trace_bound trace.1)
    (Nat.mul_le_mul b (rl ▸ len))
  have bits := rows_code_length (fun p hp => degreeOK_fits (trace.1.cap p hp))
  refine ⟨t,run,valid,compile_named_size run,proof,rows,ok,replayRun,len,sparse,?_⟩
  change (rowsCode rows).length≤((m+1)*B+1)*T
  rw [bits,Nat.add_mul ((m+1)*B) 1 T,Nat.one_mul]
  have mult := Nat.mul_le_mul_left (m+1) sparse
  rw [←Nat.mul_assoc] at mult
  exact Nat.add_le_add mult (rl ▸ len)

theorem compiled_cnf_code_bound {start : Nat} {f : Formula} {t : NamedState}
    (bd : BooleanPolynomial.Bounded start f) (valid : t.Valid start) :
    let m := t.next start
    (formulaCode (f++PvsNP.CircuitCNF.constraints start t.gates)).length≤
      (2*m+4)*(literalCount f+12*t.gates.length)+f.length+4*t.gates.length := by
  let m := t.next start
  let g := PvsNP.CircuitCNF.constraints start t.gates
  have bound : BooleanPolynomial.Bounded m (f++g) :=
    extension_cnf_bounded bd valid.wellFormed (Nat.le_refl _)
  have le := formula_length_le (f++g) m (fun l hl => by
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hl
    exact Nat.le_of_lt (bound c hc l hm))
  rw [literal_count_append,List.length_append] at le
  have lits := PvsNP.CircuitCNF.constraints_literals start t.gates
  have cls := PvsNP.CircuitCNF.constraints_clauses start t.gates
  change literalCount g≤12*t.gates.length at lits
  change g.length≤4*t.gates.length at cls
  have mul := Nat.mul_le_mul_left (2*m+4)
    (Nat.add_le_add_left lits (literalCount f))
  change (formulaCode (f++g)).length≤(2*m+4)*(literalCount f+12*t.gates.length)+f.length+4*t.gates.length
  exact Nat.le_trans le (by omega)

theorem compiled_ambient_bound {start : Nat} {f : Formula} {ss : List ResolutionProof.Step} {t : NamedState}
    (run : compileNamed start f ss=some t) :
    t.next start≤start+namedMeasure t.formula :=
  Nat.add_le_add_left (compile_named_size run) start

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
