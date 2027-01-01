import PvsNP.BooleanPCResolutionCanonicalSim
import PvsNP.BooleanPCResolutionCompileSize

/-! Structural size now depends on original formula length and the
numbered proof length, not the expanded resolution clauses. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

theorem compile_normalized_export {start : Nat} {f : Formula} {ss : List ResolutionProof.Step}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (verified : ResolutionProof.verify f ss=true) :
    ∃ t,compileNormalized start f ss=some t ∧ t.Valid start ∧
      ∃ proof,exportProof (t.next start) 3 (f++PvsNP.CircuitCNF.constraints start t.gates)=some proof ∧
        Calculus.verify (t.next start) 3 (f++PvsNP.CircuitCNF.constraints start t.gates) proof=true := by
  obtain ⟨t,run,valid,ref⟩ := compile_normalized_refutation bd width verified
  have scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤3 := by
    intro c hc
    have le := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
      (fun x hx => List.mem_eraseDups.mp hx)
    exact Nat.le_trans (by simpa [InterfaceTable.clauseScope] using le) (width c hc)
  obtain ⟨proof,ex,ok⟩ := extension_refutation_export bd valid.wellFormed
    (Nat.le_refl _) (by decide) scope ref
  exact ⟨t,run,valid,proof,ex,ok⟩

/-- A complete structural polynomial-size simulation of numbered
regular resolution on width-three inputs, independent of the
lengths of the raw expanded derived rows. -/
theorem compile_normalized_polynomial {start : Nat} {f : Formula} {ss : List ResolutionProof.Step}
    (bd : BooleanPolynomial.Bounded start f) (width : ∀ c∈f,c.length≤3)
    (verified : ResolutionProof.verify f ss=true) :
    ∃ t,compileNormalized start f ss=some t ∧ t.Valid start ∧
      t.gates.length≤(1+4*start)*f.length+(6+20*start)*ss.length ∧
      (let F := f++PvsNP.CircuitCNF.constraints start t.gates
       let m := t.next start
       let B := (m+1)^3
       let T := (B+1)*(B+3)
       ∃ proof rows,Calculus.verify m 3 F proof=true ∧ replay m 3 F proof []=some rows ∧
         proof.length≤T ∧ sparseSize rows≤B*T ∧
         (rowsCode rows).length≤((m+1)*B+1)*T) := by
  obtain ⟨t,run,valid,proof,ex,ok⟩ := compile_normalized_export bd width verified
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
  refine ⟨t,run,valid,(compile_normalized_gate_bound run).2,proof,rows,ok,replayRun,len,sparse,?_⟩
  change (rowsCode rows).length≤((m+1)*B+1)*T
  rw [bits,Nat.add_mul ((m+1)*B) 1 T,Nat.one_mul]
  have mult := Nat.mul_le_mul_left (m+1) sparse
  rw [←Nat.mul_assoc] at mult
  exact Nat.add_le_add mult (rl ▸ len)


/-- Select the original encoded input length as the ambient width.
The entire extension dimension is polynomial in that length and the
number of supplied resolution instructions. -/
theorem normalized_encoded_dimension {f : Formula} {ss : List ResolutionProof.Step}
    {t : NamedState} (run : compileNormalized (formulaCode f).length f ss=some t) :
    let N := (formulaCode f).length
    t.next N≤N+(1+4*N)*N+(6+20*N)*ss.length := by
  let N := (formulaCode f).length
  have g := (compile_normalized_gate_bound run).2
  have c := ResolutionProof.clause_count_encoded f
  have b := Nat.mul_le_mul_left (1+4*N) c
  dsimp [N] at b
  change t.next N≤_
  simp only [NamedState.next]
  omega

/-- In particular, every width-three CNF with a supplied regular
resolution refutation has a degree-three proof of a conservative
extension, with polynomial structural bounds in encoded input length
and the number of source instructions. No bound on that number for
arbitrary UNSAT formulas is assumed or established. -/
theorem normalized_encoded_simulation {f : Formula} {ss : List ResolutionProof.Step}
    (width : ∀ c∈f,c.length≤3) (verified : ResolutionProof.verify f ss=true) :
    let N := (formulaCode f).length
    ∃ t,compileNormalized N f ss=some t ∧ t.Valid N ∧
      t.next N≤N+(1+4*N)*N+(6+20*N)*ss.length ∧
      (let F := f++PvsNP.CircuitCNF.constraints N t.gates
       let m := t.next N
       let B := (m+1)^3
       let T := (B+1)*(B+3)
       ∃ proof rows,Calculus.verify m 3 F proof=true ∧ replay m 3 F proof []=some rows ∧
         proof.length≤T ∧ sparseSize rows≤B*T ∧
         (rowsCode rows).length≤((m+1)*B+1)*T) := by
  let N := (formulaCode f).length
  have bd : BooleanPolynomial.Bounded N f := fun c hc l hl => lit_lt_formula hc hl
  obtain ⟨t,run,valid,_,proof⟩ := compile_normalized_polynomial bd width verified
  exact ⟨t,run,valid,normalized_encoded_dimension run,proof⟩

/-- The same structural dimension bound in the actual unary-numbered
proof encoding, not an abstraction charging one unit per instruction. -/
theorem normalized_proof_word_dimension {f : Formula} {ss : List ResolutionProof.Step}
    {t : NamedState} {w : Bits} {cap : Nat}
    (decoded : ResolutionProof.decodeProof w=some (cap,ss))
    (run : compileNormalized (formulaCode f).length f ss=some t) :
    let N := (formulaCode f).length
    t.next N≤N+(1+4*N)*N+(6+20*N)*w.length := by
  let N := (formulaCode f).length
  have steps := ResolutionProof.decoded_bounds decoded
  have b := normalized_encoded_dimension run
  have cost := Nat.mul_le_mul_left (6+20*N) (show ss.length≤w.length by omega)
  exact Nat.le_trans b (Nat.add_le_add_left cost _) 

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
