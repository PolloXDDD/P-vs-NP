import PvsNP.WidthThreeProof
import PvsNP.ResolutionUniformCode

/-! Transport an actual extended-resolution refutation of the width
reduction to an actual refutation of the original formula. -/
set_option autoImplicit false
namespace PvsNP.CNF.WidthThree
open PvsNP.CircuitCNF (Gate WellFormed constraints)
open ResolutionProof
open ExtendedResolution (Certificate gateRecord)

theorem rows_gates_length (a q : Nat) (rows : SlotRows)
    (uniform : ∀ ls∈rows,ls.length=q) :
    (rowsGates a rows).length=(q+1)*rows.length := by
  induction rows generalizing a with
  | nil => simp [rowsGates]
  | cons ls rs ih =>
    simp only [rowsGates,List.length_append,block_gates_length,uniform ls (by simp),
      ih _ (fun t ht => uniform t (by simp [ht])),List.length_cons,Nat.mul_succ]
    omega

theorem rows_last_pin (a : Nat) (rows : SlotRows) (nonempty : rows≠[]) :
    [⟨a+(rowsGates a rows).length-1,true⟩]∈reduceRows a rows := by
  induction rows generalizing a with
  | nil => contradiction
  | cons ls rs ih =>
    cases rs with
    | nil =>
      simp [rowsGates,reduceRows,block_gates_length,blockFormula]
    | cons t ts =>
      have p := ih (a+ls.length+1) (by simp)
      apply List.mem_append_right
      change [⟨a+(rowsGates a (ls::t::ts)).length-1,true⟩]∈reduceRows (a+ls.length+1) (t::ts)
      rw [show a+(rowsGates a (ls::t::ts)).length-1=
        a+ls.length+1+(rowsGates (a+ls.length+1) (t::ts)).length-1 by
          simp only [rowsGates,List.length_append,block_gates_length]; omega]
      exact p

theorem transport_word_structural {f : Formula} {word : Bits}
    (accepted : ExtendedResolution.verifyWord (reducedFormula f) word=true) :
    ∃ target,ExtendedResolution.verifyWord f target=true ∧
      target.length≤resolutionWordCost (formulaCode f).length f.length
        ((formulaCode (reducedFormula f)).length+word.length)
        (4*(formulaCode f).length*f.length+word.length) := by
  cases dec : ExtendedResolution.decode word with
  | none => simp [ExtendedResolution.verifyWord,dec] at accepted
  | some p =>
    have valid : ExtendedResolution.verify (reducedFormula f) p=true := by
      simpa [ExtendedResolution.verifyWord,dec] using accepted
    obtain ⟨rvalid,check⟩ := ExtendedResolution.verify_exact.mp valid
    obtain ⟨enddb,runSrc,empty⟩ := (verify_iff _ _).mp check
    let N := (formulaCode f).length
    let M := (formulaCode (reducedFormula f)).length
    let rows := readRows (sourceShape f) (sourceSlots f)
    let gs := rowsGates N rows
    have orig : clausesOf rows=f := (read_rows_clauses _ _).trans (source_decodes f)
    have uniform : ∀ ls∈rows,ls.length=N := row_sizes _ _
    have lr : rows.length=f.length := read_rows_length _ _
    have gl : gs.length=(N+1)*f.length := by rw [show gs=rowsGates N rows from rfl, rows_gates_length N N rows uniform,lr]
    have bd : BooleanPolynomial.Bounded N f := fun c hc l hl => lit_lt_formula hc hl
    have bdr : BooleanPolynomial.Bounded N (clausesOf rows) := by rw [orig]; exact bd
    have ne : f≠[] := by
      intro e
      have sat : Satisfiable f := ⟨fun _ => false,by simp [e]⟩
      exact ExtendedResolution.sound valid ((reduced_formula_sat f).mpr sat)
    have nonempty : rows≠[] := by
      intro e
      apply ne
      rw [←orig,e]
      rfl
    have pin : [⟨N+gs.length-1,true⟩]∈reducedFormula f := rows_last_pin N rows nonempty
    have lt : N+gs.length-1<M := lit_lt_formula pin (show (⟨N+gs.length-1,true⟩ : Literal)∈[⟨N+gs.length-1,true⟩] by simp)
    have align : N+gs.length≤M := by omega
    let pad : List PvsNP.CircuitCNF.Gate := List.replicate (M-(N+gs.length)) (.constant false)
    let pre := gs++pad
    let combined := pre++p.gates
    have plen : N+pre.length=M := by
      simp only [pre,List.length_append,pad,List.length_replicate]; omega
    have wf0 : WellFormed N gs := gate_rows_wf (Nat.le_refl N) bdr
    have wf1 : WellFormed N pre := BooleanPolynomial.Calculus.Closure.wf_append wf0 (padding_wf _ _)
    have wf2 : WellFormed N combined := by
      apply BooleanPolynomial.Calculus.Closure.wf_append wf1
      rw [plen]
      exact ExtendedResolution.records_well_formed rvalid
    let db := f++constraints N combined
    have dbsplit : db=f++(constraints N gs++constraints (N+gs.length) pad)++constraints M p.gates := by
      unfold db combined pre
      rw [ExtendedResolution.constraints_append,ExtendedResolution.constraints_append,plen]
      simp only [List.append_assoc]
    have gsub : ∀ c∈constraints N gs,c∈db := by
      intro c hc
      rw [dbsplit]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hc))
    have fsub : ∀ c∈f,c∈db := fun c hc => List.mem_append_left _ hc
    obtain ⟨ps,mid,ok,len,cov⟩ := rows_covered (a := N) (n := N) (q := N) (rows := rows)
      (Nat.le_refl N) bdr uniform
      (fun c hc => ⟨c,fsub c (orig ▸ hc),fun _ h => h⟩) gsub
    have sourceCov : Covered (p.extended M (reducedFormula f)) mid := by
      intro c hc
      rcases List.mem_append.mp hc with h|h
      · exact cov c h
      · exact ⟨c,run_subset ok c (by rw [dbsplit]; exact List.mem_append_right _ h),fun _ hl => hl⟩
    obtain ⟨qs,out,done,oc,qlen⟩ := run_covered sourceCov runSrc
    obtain ⟨e,em,es⟩ := oc [] empty
    have ee : e=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      exact List.not_mem_nil (es l hl)
    have outEmpty : []∈out := ee ▸ em
    have runok : run db (ps++qs)=some out := by rw [run_append,ok]; exact done
    let cert : Certificate := ⟨combined.map gateRecord,ps++qs⟩
    have checked : ExtendedResolution.verify f cert=true := by
      apply ExtendedResolution.verify_exact.mpr
      refine ⟨ExtendedResolution.records_of_gates wf2,?_⟩
      change ResolutionProof.verify (f++constraints N ((combined.map gateRecord).map ExtendedResolution.GateRecord.gate)) (ps++qs)=true
      rw [ExtendedResolution.gates_of_records]
      exact (verify_iff _ _).mpr ⟨out,runok,outEmpty⟩
    have dlen := ExtendedResolution.decoded_length dec
    have G : combined.length≤M+word.length := by
      simp only [combined,List.length_append,ExtendedResolution.Certificate.gates,List.length_map]
      omega
    have S : (ps++qs).length≤4*N*f.length+word.length := by
      rw [List.length_append]
      rw [lr] at len
      omega
    exact ⟨ExtendedResolution.encode cert,by simp [ExtendedResolution.verifyWord,ExtendedResolution.roundtrip,checked],
      Nat.le_trans (resolution_certificate_code_bound bd wf2 runok) (resolution_word_cost_mono G S)⟩

end PvsNP.CNF.WidthThree
