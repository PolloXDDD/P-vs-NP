import PvsNP.ExtendedTraceEncode

/-! Conversion to the static extended trace incurs only a
polynomial increase in the actual input and certificate bits.
The construction does not rely on the length of raw resolvents
with repeated literals. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution.Trace
open PvsNP.CircuitCNF (constraints WellFormed)
open ResolutionProof (Step run natWeight)
open PolyBounds

theorem record_fit_valid {n q : Nat} {r : GateRecord}
    (le : n≤q) (big : 15≤q) (h : r.valid n=true) : RecordFits q r := by
  rcases r with ⟨a,i,j,t⟩
  cases a with
  | zero =>
    simp [GateRecord.valid] at h
    change 0≤q ∧ i≤q ∧ j≤q ∧ t≤q
    omega
  | succ a =>
    cases a with
    | zero =>
      simp [GateRecord.valid] at h
      change 1≤q ∧ i≤q ∧ j≤q ∧ t≤q
      omega
    | succ a =>
      cases a with
      | zero =>
        simp [GateRecord.valid] at h
        change 2≤q ∧ i≤q ∧ j≤q ∧ t≤q
        omega
      | succ a => simp [GateRecord.valid] at h

def augmentedCap (h : Nat) : Nat :=
  (2*h+4)*(13*h)+5*h

def innerCap (h : Nat) : Nat :=
  ResolutionProof.Trace.traceCap (2*augmentedCap h+1+h*(13*h+3))

def extendedTraceCap (h : Nat) : Nat :=
  2*h+18+4*(h+16)*h+innerCap h

theorem augmented_cap_poly : Poly augmentedCap := by
  unfold augmentedCap
  exact add (mul (add (mul (const 2) identity) (const 4)) (mul (const 13) identity))
    (mul (const 5) identity)

theorem inner_cap_poly : Poly innerCap := by
  unfold innerCap
  exact comp ResolutionProof.Trace.traceCap_poly
    (add (add (mul (const 2) augmented_cap_poly) (const 1))
      (mul identity (add (mul (const 13) identity) (const 3))))

theorem extended_trace_cap_poly : Poly extendedTraceCap := by
  unfold extendedTraceCap
  exact add (add (add (mul (const 2) identity) (const 18))
    (mul (mul (const 4) (add identity (const 16))) identity)) inner_cap_poly

/-- Source encoded proof references may be re-numbered when the
gate clauses are padded. The checked run gives a fresh bound
on all pivots and earlier clause indices, so this is a bound
on the actual converted certificate. -/
theorem convert_extended_word {f : Formula} {source : Bits}
    (ok : ExtendedResolution.verifyWord f source=true) :
    ∃ w,verify (formulaCode f) w=true ∧ w.length≤extendedTraceCap ((formulaCode f).length+source.length) := by
  cases dec : ExtendedResolution.decode source with
  | none => simp [ExtendedResolution.verifyWord,dec] at ok
  | some p =>
    have yes : ExtendedResolution.verify f p=true := by
      simpa [ExtendedResolution.verifyWord,dec] using ok
    obtain ⟨valid,refute⟩ := ExtendedResolution.verify_exact.mp yes
    let N := (formulaCode f).length
    let G := p.records.length
    let W := source.length
    let H := N+W
    let q := H+16
    let gs := p.gates
    let F := f++paddedConstraints N gs
    have plen : gs.length=G := by simp [gs,G,Certificate.gates]
    have fields := ExtendedResolution.decoded_length dec
    have gW : G≤W := by unfold G W; omega
    have sW : p.steps.length≤W := by unfold W; omega
    have nh : N+G≤H := by unfold H; omega
    have wf : WellFormed N gs := records_well_formed valid
    have bd : BooleanPolynomial.Bounded N f := fun c hc l hl => lit_lt_formula hc hl
    obtain ⟨t,runok,empty⟩ := (ResolutionProof.verify_iff _ _).mp refute
    obtain ⟨ts,out,runPad,tsLen,emp⟩ := padded_refutation runok empty
    have padFit : BooleanPolynomial.Bounded (N+G) F := by
      have fit := padded_bounded bd wf
      rwa [plen] at fit
    have codeBound : (formulaCode F).length≤augmentedCap H := by
      have code := padded_code_size bd wf
      rw [plen] at code
      have lits : literalCount f≤N := by unfold N; rw [formula_length]; omega
      have clauses : f.length≤N := ResolutionProof.clause_count_encoded f
      have a : 2*(N+G)+4≤2*H+4 := by omega
      have b : literalCount f+12*G≤13*H := by unfold H; omega
      have c := Nat.mul_le_mul a b
      change (formulaCode F).length≤_ at code
      unfold augmentedCap
      have d : f.length+4*G≤5*H := by unfold H; omega
      omega
    have fc : F.length≤5*H := by
      have len : F.length=f.length+4*G := by simp [F,padded_length,plen]
      have cl : f.length≤N := ResolutionProof.clause_count_encoded f
      unfold H
      omega
    have sh : ts.length≤H := by rw [tsLen]; unfold H; omega
    have wt := ResolutionProof.resolution_fields_weight (B := 6*H) padFit runPad (by omega)
    have ww : natWeight (ts.flatMap ResolutionProof.stepNats)≤H*(13*H+3) :=
      Nat.le_trans wt (Nat.mul_le_mul sh (by omega))
    have unarySize : (ResolutionProof.encodeProof 0 ts).length≤1+H*(13*H+3) := by
      unfold ResolutionProof.encodeProof
      rw [ResolutionProof.encode_nats_length]
      exact Nat.add_le_add_left ww _
    let inner := ResolutionProof.Trace.encodeChecked F ts out
    have innerOK : ResolutionProof.Trace.verify (formulaCode F) inner=true :=
      ResolutionProof.Trace.checked_encode runPad emp
    have innerSize : inner.length≤innerCap H := by
      have u := ResolutionProof.Trace.converted_length runPad
      change inner.length≤ResolutionProof.Trace.traceCap (2*(formulaCode F).length+(ResolutionProof.encodeProof 0 ts).length) at u
      apply Nat.le_trans u
      unfold innerCap
      apply ResolutionProof.Trace.traceCap_mono
      omega
    have cnt : p.records.length≤q := by
      change G≤q
      unfold q H
      omega
    have fit : ∀ r∈p.records,RecordFits q r := by
      intro r hr
      obtain ⟨i,hi,e⟩ := List.getElem_of_mem hr
      have v := (records_valid_index.mp valid) i hi
      rw [e] at v
      exact record_fit_valid (by change N+i≤q; unfold q H; omega) (by unfold q; omega) v
    let w := encode q p.records inner
    have checked : verify (formulaCode f) w=true := encode_verified cnt fit valid innerOK
    refine ⟨w,checked,?_⟩
    have len := encode_length q p.records inner fit
    change w.length=_ at len
    rw [len]
    change q+1+(G+1)+recordSize q*G+inner.length≤extendedTraceCap H
    have a : 4*q*G≤4*(H+16)*H :=
      Nat.mul_le_mul_left (4*q) (by unfold H; omega)
    have qeq : q=H+16 := rfl
    unfold extendedTraceCap recordSize
    omega

/-- Soundness and completeness of the static relation for canonical
formula words. Polynomial completeness still requires short source
proofs; the size conversion itself is unconditional. -/
theorem static_iff_unsat (f : Formula) :
    (∃ w,verify (formulaCode f) w=true) ↔ ¬Satisfiable f := by
  constructor
  · rintro ⟨_,h⟩
    exact sound_canonical h
  · intro h
    obtain ⟨source,ok⟩ := ExtendedResolution.word_complete h
    obtain ⟨w,checked,_⟩ := convert_extended_word ok
    exact ⟨w,checked⟩

end PvsNP.CNF.ExtendedResolution.Trace
