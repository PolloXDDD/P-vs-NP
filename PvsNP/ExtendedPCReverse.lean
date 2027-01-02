import PvsNP.ResolutionExplicitSimulation

/-! Reverse simulation for the actual degree-three extended
polynomial certificate word. Existing extension declarations
are retained; degree three bounds the explicit row expansion. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedPC
open PvsNP.CircuitCNF (constraints WellFormed)
open BooleanPolynomial (constant Poly)
open BooleanPolynomial.Calculus.Closure (replay_chronological normal_row_length_bound)
open ResolutionProof (natWeight)

theorem decode_fields_length {ns : List Nat} {ss : List BooleanPolynomial.Calculus.Step}
    (h : decodeSteps ns=some ss) : ns.length=4*ss.length := by
  induction ns using decodeSteps.induct generalizing ss with
  | case1 => simp [decodeSteps] at h; subst ss; rfl
  | case2 i ns ih =>
    cases e : decodeSteps ns with
    | none => simp [decodeSteps,e] at h
    | some ts =>
      simp [decodeSteps,e] at h
      subst ss
      have z := ih e
      simp only [List.length_cons]
      omega
  | case3 i j ns ih =>
    cases e : decodeSteps ns with
    | none => simp [decodeSteps,e] at h
    | some ts =>
      simp [decodeSteps,e] at h
      subst ss
      have z := ih e
      simp only [List.length_cons]
      omega
  | case4 i j ns ih =>
    cases e : decodeSteps ns with
    | none => simp [decodeSteps,e] at h
    | some ts =>
      simp [decodeSteps,e] at h
      subst ss
      have z := ih e
      simp only [List.length_cons]
      omega
  | case5 i j ns ih =>
    cases e : decodeSteps ns with
    | none => simp [decodeSteps,e] at h
    | some ts =>
      simp [decodeSteps,e] at h
      subst ss
      have z := ih e
      simp only [List.length_cons]
      omega
  | case6 t hn h0 h1 h2 h3 =>
    have e : decodeSteps t=none := by
      rw [decodeSteps.eq_6]
      · exact hn
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    rw [e] at h
    contradiction

theorem decoded_fields_bound {word : Bits} {p : Certificate} (h : decode word=some p) :
    1+5*p.records.length+4*p.steps.length≤word.length := by
  unfold decode at h
  cases e : ResolutionProof.readNats word 0 with
  | none => simp [e] at h
  | some ns =>
    cases ns with
    | nil => simp [e] at h
    | cons k ns =>
      cases r : ExtendedResolution.decodePrefix k ns with
      | none => simp [e,r] at h
      | some pair =>
        obtain ⟨rs,rest⟩ := pair
        cases q : decodeSteps rest with
        | none => simp [e,r,q] at h
        | some ss =>
          simp [e,r,q] at h
          subst p
          obtain ⟨cnt,len⟩ := ExtendedResolution.prefix_length r
          have stepLen := decode_fields_length q
          have mass := ResolutionProof.read_weight e
          have low := ResolutionProof.weight_ge_length ns
          simp only [natWeight,Nat.zero_add] at mass
          change 1+5*rs.length+4*ss.length≤word.length
          omega

theorem degree_three_reverse_certificate {f : Formula} {p : Certificate}
    (checked : verify f p=true) :
    let N := (formulaCode f).length
    let n := N+p.records.length
    let R := (n+1)^3
    let K := N+3
    let x : ResolutionProof.TransportMeasures := ⟨n,R,K,N,f.length,p.steps.length⟩
    ∃ word,ExtendedResolution.verifyWord f word=true ∧
      word.length≤ResolutionProof.fullTransportCost x := by
  let N := (formulaCode f).length
  let n := N+p.records.length
  let R := (n+1)^3
  let K := N+3
  let x : ResolutionProof.TransportMeasures := ⟨n,R,K,N,f.length,p.steps.length⟩
  let F := f++constraints N p.gates
  have v := Bool.and_eq_true_iff.mp checked
  have wf : WellFormed N p.gates := ExtendedResolution.records_well_formed v.1
  have plen : p.gates.length=p.records.length := by simp [Certificate.gates]
  have pc : BooleanPolynomial.Calculus.verify n 3 F p.steps=true := v.2
  obtain ⟨rows,replayed,trace,one⟩ := BooleanPolynomial.Calculus.Closure.checked_refuting_trace pc
  have bd : BooleanPolynomial.Bounded n F :=
    (BooleanPolynomial.Refutation.bounded_check_iff _ _).mp (Bool.and_eq_true_iff.mp pc).1
  have kb : ∀ c∈F,c.length≤K := by
    intro c hc
    rcases List.mem_append.mp hc with a|b
    · exact Nat.le_trans (ResolutionProof.clause_width_encoded a) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ExtendedResolution.constraints_width N p.gates c b) (Nat.le_add_left _ _)
  have bound : ∀ q∈rows,q.length≤R := fun q h =>
    Nat.le_trans (normal_row_length_bound (trace.normal q h) (trace.cap q h))
      (BooleanPolynomial.Degree.basis_count n 3)
  obtain ⟨gs,ss,out,gw,len,runok,sl,empty⟩ :=
    ResolutionProof.full_resolution_refutation_uniform bd kb replayed bound one
  let combined := p.gates++gs
  have cw : WellFormed N combined := by
    apply BooleanPolynomial.Calculus.Closure.wf_append wf
    rwa [plen]
  have actual : ResolutionProof.run (f++constraints N combined) ss=some out := by
    unfold combined
    rw [ExtendedResolution.constraints_append,← List.append_assoc,plen]
    exact runok
  let cert : ExtendedResolution.Certificate := ⟨combined.map ExtendedResolution.gateRecord,ss⟩
  have yes : ExtendedResolution.verify f cert=true := by
    apply ExtendedResolution.verify_exact.mpr
    refine ⟨ExtendedResolution.records_of_gates cw,?_⟩
    change ResolutionProof.verify (f++constraints N ((combined.map ExtendedResolution.gateRecord).map ExtendedResolution.GateRecord.gate)) ss=true
    rw [ExtendedResolution.gates_of_records]
    exact (ResolutionProof.verify_iff _ _).mpr ⟨out,actual,empty⟩
  have G : combined.length≤n+ResolutionProof.uniformFullGateCost n R K*p.steps.length := by
    simp only [combined,List.length_append,plen]
    have a : p.records.length≤n := by unfold n; omega
    exact Nat.add_le_add a len
  have bN : BooleanPolynomial.Bounded N f := fun c hc l hl => lit_lt_formula hc hl
  refine ⟨ExtendedResolution.encode cert,by simp [ExtendedResolution.verifyWord,ExtendedResolution.roundtrip,yes],?_⟩
  exact Nat.le_trans (ResolutionProof.resolution_certificate_code_bound bN cw actual)
    (ResolutionProof.resolution_word_cost_mono G sl)

theorem cubic_budget_bound (b : Bound) (s : Nat) :
    b.atSize ((s+1)^3+3)≤(⟨b.c*5^b.k,3*b.k⟩ : Bound).atSize s := by
  have one : 1≤(s+1)^3 := Nat.one_le_pow _ _ (by omega)
  have le : (s+1)^3+3+1≤5*(s+1)^3 := by omega
  have pow := Nat.pow_le_pow_left le b.k
  have cost := Nat.mul_le_mul_left b.c pow
  unfold Bound.atSize
  rw [Nat.mul_pow] at cost
  change b.c * ((s+1)^3+3+1)^b.k≤(b.c*5^b.k)*(s+1)^(3*b.k)
  rw [Nat.pow_mul, Nat.mul_assoc]
  -- The target exponent is the fixed product 3*b.k.
  exact cost

/-- The actual compressed degree-three source word suffices here:
its degree cap ensures a polynomial bound on all replay rows.
This is a proof-size bound, not a computation-time guarantee. -/
theorem reverse_degree_three_word :
    ∃ b : Bound,∀ f w,verifyWord f w=true →
      ∃ v,ExtendedResolution.verifyWord f v=true ∧
        v.length≤b.atSize ((formulaCode f).length+w.length) := by
  obtain ⟨b,hb⟩ := ResolutionProof.full_transport_polynomial
  refine ⟨⟨b.c*5^b.k,3*b.k⟩,?_⟩
  intro f w ok
  cases e : decode w with
  | none => simp [verifyWord,e] at ok
  | some p =>
    have yes : verify f p=true := by simpa [verifyWord,e] using ok
    let N := (formulaCode f).length
    let n := N+p.records.length
    let R := (n+1)^3
    let K := N+3
    let s := N+w.length
    let x : ResolutionProof.TransportMeasures := ⟨n,R,K,N,f.length,p.steps.length⟩
    have fields := decoded_fields_bound e
    have nl : n≤s := by unfold n s; omega
    have rp : R≤(s+1)^3 := Nat.pow_le_pow_left (Nat.add_le_add_right nl 1) 3
    have sp : s+1≤(s+1)^3 := by
      have h := Nat.pow_le_pow_right (n := s+1) (by omega) (show 1≤3 by decide)
      simpa only [Nat.pow_one] using h
    have fl : f.length≤N := ResolutionProof.clause_count_encoded f
    have inside : x.Within ((s+1)^3+3) := by
      change n≤_ ∧ R≤_ ∧ K≤_ ∧ N≤_ ∧ f.length≤_ ∧ p.steps.length≤_
      unfold K s at *
      omega
    obtain ⟨v,checked,len⟩ := degree_three_reverse_certificate yes
    exact ⟨v,checked,Nat.le_trans len (Nat.le_trans (hb x _ inside) (cubic_budget_bound b s))⟩

end PvsNP.CNF.ExtendedPC
