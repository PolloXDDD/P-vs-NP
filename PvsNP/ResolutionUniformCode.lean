import PvsNP.ResolutionUniformReplay
import PvsNP.ExtendedPCSize

/-! The actual extended-resolution word has unary-delimited gate
records and numbered resolution references. Bound their real bit
length, including every pivot and chronological parent index. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly constant)
open PvsNP.CircuitCNF (Gate constraints WellFormed)
open ExtendedResolution (Certificate gateRecord recordNats)

theorem resolution_step_weight {m : Nat} {f g : Formula} {s : Step}
    (fit : BooleanPolynomial.Bounded m f) (ok : step f s=some g) :
    natWeight (stepNats s)≤m+2*f.length+3 := by
  obtain ⟨p,q,hp,hq,v,_⟩ := step_spec ok
  have a := (List.getElem?_eq_some_iff.mp hp).1
  have b := (List.getElem?_eq_some_iff.mp hq).1
  have c := BooleanPolynomial.Calculus.Closure.valid_pivot_bounded
    (fit p (List.mem_of_getElem? hp)) v
  simp only [stepNats,natWeight]
  omega

theorem resolution_fields_weight {m B : Nat} {f out : Formula} {ss : List Step}
    (fit : BooleanPolynomial.Bounded m f) (ok : run f ss=some out)
    (bound : f.length+ss.length≤B) :
    natWeight (ss.flatMap stepNats)≤ss.length*(m+2*B+3) := by
  induction ss generalizing f with
  | nil => simp [natWeight]
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at ok
    | some g =>
      have rest : run g ss=some out := by simpa [run,e] using ok
      have len := step_length e
      have b : g.length+ss.length≤B := by simp only [List.length_cons] at bound; omega
      have tail := ih (Mask.step_bounded e fit) rest b
      have head := resolution_step_weight fit e
      have hd : natWeight (stepNats s)≤m+2*B+3 := by
        simp only [List.length_cons] at bound
        omega
      simp only [List.flatMap_cons,weight_append,List.length_cons]
      rw [Nat.succ_mul]
      change natWeight (stepNats s)+natWeight (ss.flatMap stepNats)≤ss.length*(m+2*B+3)+(m+2*B+3)
      rw [Nat.add_comm (natWeight (stepNats s))]
      exact Nat.add_le_add tail hd

def resolutionWordCost (n F G S : Nat) : Nat :=
  1+G*(2*(n+G)+22)+S*(n+G+2*(F+4*G+S)+3)

theorem resolution_word_cost_mono {n F G S g s : Nat}
    (hg : g≤G) (hs : s≤S) :
    resolutionWordCost n F g s≤resolutionWordCost n F G S := by
  have a : 2*(n+g)+22≤2*(n+G)+22 := by omega
  have b : n+g+2*(F+4*g+s)+3≤n+G+2*(F+4*G+S)+3 := by omega
  unfold resolutionWordCost
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul hg a) 1) (Nat.mul_le_mul hs b)

theorem resolution_certificate_code_bound {n : Nat} {f out : Formula} {gs : List PvsNP.CircuitCNF.Gate}
    {ss : List Step} (bd : BooleanPolynomial.Bounded n f) (wf : WellFormed n gs)
    (ok : run (f++constraints n gs) ss=some out) :
    (ExtendedResolution.encode ⟨gs.map gateRecord,ss⟩).length≤
      resolutionWordCost n f.length gs.length ss.length := by
  have fit : BooleanPolynomial.Bounded (n+gs.length) (f++constraints n gs) :=
    BooleanPolynomial.Calculus.Closure.extension_cnf_bounded bd wf (Nat.le_refl _)
  have cnt := PvsNP.CircuitCNF.constraints_clauses n gs
  have gb := ExtendedPC.gate_fields_weight wf (Nat.le_refl (n+gs.length))
  have sb := resolution_fields_weight (B := f.length+4*gs.length+ss.length) fit ok
    (by simp only [List.length_append]; omega)
  rw [ExtendedResolution.encode,encode_nats_length]
  simp only [List.length_map,natWeight,weight_append]
  have e : gs.length*(2*(n+gs.length)+22)=gs.length*(2*(n+gs.length)+21)+gs.length := by
    change gs.length*((2*(n+gs.length)+21)+1)=_
    rw [Nat.mul_add,Nat.mul_one]
  unfold resolutionWordCost
  rw [e]
  omega

theorem padding_wf (start count : Nat) :
    WellFormed start (List.replicate count (.constant false)) := by
  induction count generalizing start with
  | zero => trivial
  | succ k ih =>
    exact ⟨trivial,ih (start+1)⟩

/-- The target's ambient width is fixed by its actual input word.
If the source chooses a different ambient width, a fresh constant
padding of at most that width is sufficient. All original variables
remain untouched; the ordinary source proof still uses the same
coordinates, and the new gate allocation starts after the padding. -/
theorem full_resolution_word_uniform {f : Formula} {n d R K : Nat}
    {src : List BooleanPolynomial.Calculus.Step} {rows : List Poly}
    (bd : BooleanPolynomial.Bounded n f) (kb : ∀ c∈f,c.length≤K)
    (ok : BooleanPolynomial.Calculus.replay n d f src []=some rows)
    (bound : ∀ p∈rows,p.length≤R) (one : constant n 1∈rows) :
    ∃ word,ExtendedResolution.verifyWord f word=true ∧
      word.length≤resolutionWordCost (formulaCode f).length f.length
        (n+uniformFullGateCost n R K*src.length)
        (uniformFullProofCost n R K*src.length+localSteps 6 3+1) := by
  let N := (formulaCode f).length
  let pad : List PvsNP.CircuitCNF.Gate := List.replicate n (.constant false)
  let fresh := N+pad.length
  let db := f++constraints N pad
  obtain ⟨gs,ps,mid,more,wf,len,check,pl,_,tab⟩ :=
    simulate_full_replay_uniform (fresh := fresh) (by simp [fresh,pad])
      (empty_row_table db n fresh) bd (fun _ h => List.mem_append_left _ h) kb ok bound
  obtain ⟨qs,out,done,ql,empty⟩ := table_constant_refutation tab one
  let combined := pad++gs
  have cw : WellFormed N combined :=
    BooleanPolynomial.Calculus.Closure.wf_append (padding_wf N n) wf
  have runok : run (f++constraints N combined) (ps++qs)=some out := by
    rw [run_append]
    unfold combined
    rw [ExtendedResolution.constraints_append,← List.append_assoc,check]
    exact done
  let cert : Certificate := ⟨combined.map gateRecord,ps++qs⟩
  have checked : ExtendedResolution.verify f cert=true := by
    apply ExtendedResolution.verify_exact.mpr
    refine ⟨ExtendedResolution.records_of_gates cw,?_⟩
    change ResolutionProof.verify (f++constraints N ((combined.map gateRecord).map ExtendedResolution.GateRecord.gate)) (ps++qs)=true
    rw [ExtendedResolution.gates_of_records]
    exact (verify_iff _ _).mpr ⟨out,runok,empty⟩
  have G : combined.length≤n+uniformFullGateCost n R K*src.length := by
    simp only [combined,List.length_append,pad,List.length_replicate]
    exact Nat.add_le_add_left len _
  have S : (ps++qs).length≤uniformFullProofCost n R K*src.length+localSteps 6 3+1 := by
    rw [List.length_append]
    omega
  have bN : BooleanPolynomial.Bounded N f := fun c hc l hl => lit_lt_formula hc hl
  exact ⟨ExtendedResolution.encode cert,by simp [ExtendedResolution.verifyWord,ExtendedResolution.roundtrip,checked],
    Nat.le_trans (resolution_certificate_code_bound bN cw runok) (resolution_word_cost_mono G S)⟩

end PvsNP.CNF.ResolutionProof
