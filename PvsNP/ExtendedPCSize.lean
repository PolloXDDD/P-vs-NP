import PvsNP.ExtendedPCCode

/-! Bounds for the actual output bit word, including all gate
declarations and all referenced line indices. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedPC
open PvsNP.CircuitCNF (Gate WellFormed constraints)
open BooleanPolynomial
open BooleanPolynomial.Calculus (Step replay next raw)
open BooleanPolynomial.Calculus.Closure (replay_length_exact)
open ResolutionProof (natWeight weight_append)
open ExtendedResolution (recordNats gateRecord boolNat)

theorem bool_nat_le (b : Bool) : boolNat b≤1 := by cases b <;> decide

theorem record_weight {n : Nat} {g : Gate} (valid : g.valid n) :
    natWeight (recordNats (gateRecord g))≤2*n+21 := by
  cases g with
  | constant b =>
    have h := bool_nat_le b
    simp only [gateRecord,recordNats,natWeight]
    omega
  | unary i f =>
    have a := bool_nat_le (f false)
    have b := bool_nat_le (f true)
    change i<n at valid
    simp only [gateRecord,recordNats,natWeight]
    omega
  | binary i j f =>
    have a := bool_nat_le (f false false)
    have b := bool_nat_le (f false true)
    have c := bool_nat_le (f true false)
    have d := bool_nat_le (f true true)
    change i<n ∧ j<n at valid
    simp only [gateRecord,recordNats,natWeight]
    omega

theorem gate_fields_weight {n m : Nat} {gs : List Gate}
    (wf : WellFormed n gs) (bound : n+gs.length≤m) :
    natWeight ((gs.map gateRecord).flatMap recordNats)≤gs.length*(2*m+21) := by
  induction gs generalizing n with
  | nil => simp [natWeight]
  | cons g gs ih =>
    have h := record_weight wf.1
    have t := ih wf.2 (by simp at bound; omega)
    simp only [List.map_cons,List.flatMap_cons,weight_append,List.length_cons]
    rw [Nat.succ_mul]
    simp only [List.length_cons] at bound
    have h' : natWeight (recordNats (gateRecord g))≤2*m+21 := by omega
    exact Nat.add_le_add h' t |> fun z => by rwa [Nat.add_comm (2*m+21)] at z

theorem step_weight_of_raw {n d : Nat} {f : Formula} {rows : List Poly}
    {s : Step} {p : Poly} (h : raw n d f rows s=some p) :
    natWeight (stepFields s)≤2*(n+f.length+rows.length)+8 := by
  cases s with
  | input i =>
    unfold raw at h
    cases e : f[i]? with
    | none => simp [e] at h
    | some c =>
      have lt := (List.getElem?_eq_some_iff.mp e).1
      simp only [stepFields,natWeight]
      omega
  | add i j =>
    unfold raw at h
    cases ei : rows[i]? with
    | none => simp [ei] at h
    | some a =>
      cases ej : rows[j]? with
      | none => simp [ei,ej] at h
      | some b =>
        have il := (List.getElem?_eq_some_iff.mp ei).1
        have jl := (List.getElem?_eq_some_iff.mp ej).1
        simp only [stepFields,natWeight]
        omega
  | multiply i l =>
    unfold raw at h
    cases ei : rows[i]? with
    | none => simp [ei] at h
    | some a =>
      have il := (List.getElem?_eq_some_iff.mp ei).1
      have jl : l.index<n := by
        by_cases yes : l.index<n
        · exact yes
        · simp [ei,yes] at h
      have sign := bool_nat_le l.positive
      simp only [stepFields,natWeight]
      omega

theorem step_weight_of_next {n d : Nat} {f : Formula} {rows : List Poly}
    {s : Step} {p : Poly} (h : next n d f rows s=some p) :
    natWeight (stepFields s)≤2*(n+f.length+rows.length)+8 := by
  unfold next at h
  cases e : raw n d f rows s with
  | none => simp [e] at h
  | some q => exact step_weight_of_raw e

theorem replay_fields_weight {n d R : Nat} {f : Formula} {ss : List Step} {rows out : List Poly}
    (h : replay n d f ss rows=some out) (bound : rows.length+ss.length≤R) :
    natWeight (ss.flatMap stepFields)≤ss.length*(2*(n+f.length+R)+8) := by
  induction ss generalizing rows with
  | nil => simp [natWeight]
  | cons s ss ih =>
    simp only [replay] at h
    cases e : next n d f rows s with
    | none => simp [e] at h
    | some p =>
      have rest : replay n d f ss (rows++[p])=some out := by simpa [e] using h
      have tail := ih rest (by simp at bound ⊢; omega)
      have head := step_weight_of_next e
      simp only [List.flatMap_cons,weight_append,List.length_cons]
      rw [Nat.succ_mul]
      simp only [List.length_cons] at bound
      have hd : natWeight (stepFields s)≤2*(n+f.length+R)+8 := by omega
      exact Nat.add_le_add hd tail |> fun z => by rwa [Nat.add_comm (2*(n+f.length+R)+8)] at z

/-- Exact output words have a polynomial bound even with unary
references. The source computations themselves are not assigned an
unverified running-time bound. -/
theorem from_gates_code_bound {n : Nat} {f : Formula} {gs : List Gate} {ss : List Step}
    {rows : List Poly} (wf : WellFormed n gs)
    (h : replay (n+gs.length) 3 (f++constraints n gs) ss []=some rows) :
    (encode (fromGates gs ss)).length≤
      1+gs.length*(2*(n+gs.length)+22)+
        ss.length*(2*(n+gs.length+f.length+4*gs.length+ss.length)+8) := by
  have g := gate_fields_weight wf (Nat.le_refl (n+gs.length))
  have a := replay_fields_weight (R := ss.length) h (by simp)
  have cnt := PvsNP.CircuitCNF.constraints_clauses n gs
  have b := Nat.mul_le_mul_left ss.length
    (show 2*(n+gs.length+(f++constraints n gs).length+ss.length)+8≤
      2*(n+gs.length+f.length+4*gs.length+ss.length)+8 by simp only [List.length_append]; omega)
  have c := Nat.le_trans a b
  rw [encode,ResolutionProof.encode_nats_length]
  simp only [fromGates,List.length_map,natWeight,weight_append]
  have cost : gs.length*(2*(n+gs.length)+22)=gs.length*(2*(n+gs.length)+21)+gs.length := by
    change gs.length*((2*(n+gs.length)+21)+1)=_
    rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Polynomial-size simulation in the actual input and output word
encodings. The constructive certificate retains a genuine checked
degree-three refutation of the conservative extension. -/
theorem simulate_resolution_word {f : Formula} {w : Bits}
    (width : ∀ c∈f,c.length≤3) (ok : ExtendedResolution.verifyWord f w=true) :
    let N := (formulaCode f).length
    let W := w.length
    let H := N+W
    let M := H+(1+4*H)*(N+4*W)+(6+20*H)*W
    let B := (M+1)^3
    let T := (B+1)*(B+3)
    ∃ v,verifyWord f v=true ∧
      v.length≤1+M*(2*M+22)+T*(2*(M+N+4*M+T)+8) := by
  let N := (formulaCode f).length
  let W := w.length
  let H := N+W
  let M := H+(1+4*H)*(N+4*W)+(6+20*H)*W
  let B := (M+1)^3
  let T := (B+1)*(B+3)
  obtain ⟨gs,wf,_,dim,_,ss,rows,yes,replayed,len,_,_⟩ :=
    ExtendedResolution.simulate_word_resources width ok
  let m := N+gs.length
  have dm : m≤M := dim
  have dG : gs.length≤M := by dsimp [m] at dm; omega
  have db : (m+1)^3≤B := Nat.pow_le_pow_left (by omega) _
  have dl : ss.length≤T := Nat.le_trans len (Nat.mul_le_mul (Nat.add_le_add_right db 1) (Nat.add_le_add_right db 3))
  have code := from_gates_code_bound wf replayed
  have c : f.length≤N := ResolutionProof.clause_count_encoded f
  have gate := Nat.mul_le_mul dG (show 2*m+22≤2*M+22 by omega)
  have line := Nat.mul_le_mul dl
    (show 2*(m+f.length+4*gs.length+ss.length)+8≤2*(M+N+4*M+T)+8 by omega)
  refine ⟨encode (fromGates gs ss),?_,?_⟩
  · simp [verifyWord,roundtrip,from_gates_checked wf yes]
  · change (encode (fromGates gs ss)).length≤1+M*(2*M+22)+T*(2*(M+N+4*M+T)+8)
    change (encode (fromGates gs ss)).length≤1+gs.length*(2*m+22)+
      ss.length*(2*(m+f.length+4*gs.length+ss.length)+8) at code
    omega

theorem width_three_word_complete {f : Formula}
    (width : ∀ c∈f,c.length≤3) (unsat : ¬Satisfiable f) :
    ∃ v,verifyWord f v=true := by
  obtain ⟨w,ok⟩ := ExtendedResolution.word_complete unsat
  obtain ⟨v,yes,_⟩ := simulate_resolution_word width ok
  exact ⟨v,yes⟩

theorem width_three_word_iff {f : Formula} (width : ∀ c∈f,c.length≤3) :
    (∃ v,verifyWord f v=true) ↔ ¬Satisfiable f :=
  ⟨fun ⟨_,ok⟩ => word_sound ok,width_three_word_complete width⟩

end PvsNP.CNF.ExtendedPC
