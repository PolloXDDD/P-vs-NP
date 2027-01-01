import PvsNP.ResolutionTraceMachine

/-! Explicit certificate expansion costs. Converting a numbered
resolution trace to the padded trace incurs only polynomial output
growth in the original encoded CNF and unary proof length, not
in the expanded sparse algebraic certificate size. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.Trace
open PolyBounds

theorem step_sum_weight (ss : List Step) :
    natWeight (ss.flatMap stepNats)=stepSum ss+3*ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,weight_append,ih]
    change (s.pivot+1+(s.pos+1+(s.neg+1+0)))+(stepSum ss+3*ss.length)=
      stepSum (s::ss)+3*(ss.length+1)
    rw [stepSum]
    omega

theorem choose_bound (f : Formula) (ss : List Step) :
    chooseQ f ss≤2*(formulaCode f).length+(encodeProof 0 ss).length := by
  have m := clause_count_encoded f
  have mx := step_max_sum ss
  unfold chooseQ encodeProof
  rw [encode_nats_length,natWeight,step_sum_weight]
  omega

/-- A simple monotone polynomial upper bound for the full word. -/
def traceCap (q : Nat) : Nat :=
  2*q+3+(q+2)*q*q+2*(q+1)*q+3*q*q

theorem traceCap_mono {q r : Nat} (h : q≤r) : traceCap q≤traceCap r := by
  have a := Nat.mul_le_mul_right 2 h
  have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right h 2) h) h
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h 1)) h
  have d := Nat.mul_le_mul (Nat.mul_le_mul_left 3 h) h
  unfold traceCap
  omega

theorem traceCap_poly : Poly traceCap := by
  unfold traceCap
  exact add (add (add (add (mul (const 2) identity) (const 3))
    (mul (mul (add identity (const 2)) identity) identity))
    (mul (mul (const 2) (add identity (const 1))) identity))
    (mul (mul (const 3) identity) identity)

theorem checked_length {f t : Formula} {ss : List Step}
    (run : ResolutionProof.run f ss=some t) :
    (encodeChecked f ss t).length≤traceCap (chooseQ f ss) := by
  let q := chooseQ f ss
  let g := t.map (Mask.encodeRow (q+1))
  have fit : ∀ c∈f,∀ l∈c,l.index≤q := by
    intro c hc l hl
    have e := lit_lt_formula hc hl
    dsimp [q,chooseQ]; omega
  have rect : Mask.Rect (q+1) g := by
    intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    simp
  have fields : ∀ s∈ss,s.pivot≤q ∧ s.pos≤q ∧ s.neg≤q := by
    intro s hs
    obtain ⟨a,b,c⟩ := step_max_bound ss s hs
    dsimp [q,chooseQ]; omega
  have len : g.length=f.length+ss.length := by simpa [g] using run_length run
  have cnt : f.length+ss.length≤q := by dsimp [q,chooseQ]; omega
  have mf : f.length≤q := by omega
  have sf : ss.length≤q := by omega
  change (encode q f ss g).length≤traceCap q
  unfold encode
  rw [List.length_append,encode_nats_length,payload_length q f ss g fit rect len fields]
  simp only [natWeight,Shape.payloadSize,Shape.origSize,Shape.dbSize,Shape.stepSize,Shape.slotSize,Shape.width,Shape.rows]
  have a : (q+2)*(q*f.length)≤(q+2)*q*q := by
    rw [Nat.mul_assoc (q+2)]
    exact Nat.mul_le_mul_left (q+2) (Nat.mul_le_mul_left q mf)
  have b := Nat.mul_le_mul_left (2*(q+1)) cnt
  have c := Nat.mul_le_mul_left (3*q) sf
  unfold traceCap
  omega

theorem converted_length {f t : Formula} {ss : List Step} (run : ResolutionProof.run f ss=some t) :
    (encodeChecked f ss t).length≤traceCap (2*(formulaCode f).length+(encodeProof 0 ss).length) :=
  Nat.le_trans (checked_length run) (traceCap_mono (choose_bound f ss))

/-- If every unsatisfiable CNF has a polynomial-length numbered
resolution proof, the complement of the concrete SAT language is
in NP. All verification transition costs have now been proved;
this theorem leaves only the uniform proof-size hypothesis. -/
theorem complement_inNP_of_numbered_short (size : Bound)
    (short : ∀ f : Formula,¬Satisfiable f→∃ ss : List Step,
      ResolutionProof.verify f ss=true ∧
      (encodeProof 0 ss).length≤size.atSize (formulaCode f).length) :
    InNP (fun x => ¬LanguageOfCNF x) := by
  let Q := fun n => 2*n+size.atSize n
  have qpoly : Poly Q := add (mul (const 2) identity) (ofBound size)
  obtain ⟨b,hb⟩ := comp traceCap_poly qpoly
  apply complement_inNP_of_short b
  intro x h
  cases e : Decode.decodeFormula x with
  | none => exact ⟨[],Nat.zero_le _,by simp [verifyComplement,e]⟩
  | some f =>
    have ex := Decode.decode_sound e
    have unsat : ¬Satisfiable f := by rwa [←ex,language_iff_sat] at h
    obtain ⟨ss,ok,l⟩ := short f unsat
    obtain ⟨t,run,emp⟩ := (verify_iff f ss).mp ok
    refine ⟨encodeChecked f ss t,?_,?_⟩
    · have conv := converted_length run
      rw [ex] at conv l
      exact Nat.le_trans conv (Nat.le_trans (traceCap_mono (Nat.add_le_add_left l _)) (hb x.length))
    · simpa [verifyComplement,e,ex] using checked_encode run emp

end PvsNP.CNF.ResolutionProof.Trace
