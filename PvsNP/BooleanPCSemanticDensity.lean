import PvsNP.BooleanPCSemanticReplay

/-! The all-strip density is an exact finite observable, not a
quantification over infinitely many new variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open VariableElimination (strip)

def semanticLengths (S : Clause→Poly) (out : Formula) : List Nat :=
  out.flatMap fun c => (S c).length::c.map fun l => (S (strip l.index c)).length

def semanticDensityValue (S : Clause→Poly) (out : Formula) : Nat :=
  (semanticLengths S out).foldr max 0

theorem semantic_length_mem_iff {S : Clause→Poly} {out : Formula} {k : Nat} :
    k∈semanticLengths S out ↔ ∃ c∈out,
      k=(S c).length ∨ ∃ l∈c,k=(S (strip l.index c)).length := by
  simp only [semanticLengths,List.mem_flatMap,List.mem_cons,List.mem_map]
  constructor
  · rintro ⟨c,hc,h|⟨l,hl,e⟩⟩
    · exact ⟨c,hc,.inl h⟩
    · exact ⟨c,hc,.inr ⟨l,hl,e.symm⟩⟩
  · rintro ⟨c,hc,h|⟨l,hl,e⟩⟩
    · exact ⟨c,hc,.inl h⟩
    · exact ⟨c,hc,.inr ⟨l,hl,e.symm⟩⟩

theorem max_list_le {xs : List Nat} {R : Nat} (h : ∀ k∈xs,k≤R) :
    xs.foldr max 0≤R := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨h x (by simp),ih (fun k hk => h k (by simp [hk]))⟩

theorem semantic_density_iff {S : Clause→Poly} {out : Formula} {R : Nat} :
    SemanticDensity S out R ↔ semanticDensityValue S out≤R := by
  constructor
  · intro h
    apply max_list_le
    intro k hk
    obtain ⟨c,hc,e|⟨l,_,e⟩⟩ := semantic_length_mem_iff.mp hk
    · rw [e]; exact (h c hc).1
    · rw [e]; exact (h c hc).2 _
  · intro h c hc
    have first : (S c).length≤R :=
      Nat.le_trans (PvsNP.Criterion.le_max (semantic_length_mem_iff.mpr ⟨c,hc,.inl rfl⟩)) h
    refine ⟨first,?_⟩
    intro x
    by_cases e : ∃ l∈c,l.index=x
    · obtain ⟨l,hl,rfl⟩ := e
      exact Nat.le_trans (PvsNP.Criterion.le_max
        (semantic_length_mem_iff.mpr ⟨c,hc,.inr ⟨l,hl,rfl⟩⟩)) h
    · have same : strip x c=c := by
        apply List.filter_eq_self.mpr
        intro l hl
        simp [show l.index≠x from fun he => e ⟨l,hl,he⟩]
      simpa [same] using first

def erDensityValue (n : Nat) (f : Formula) (p : ExtendedResolution.Certificate) : Nat :=
  let start := (formulaCode f).length
  let m := start+p.records.length
  match ResolutionProof.run (p.extended start f) p.steps with
  | none => 0
  | some out => semanticDensityValue (semanticRow n m start p.gates) out

theorem er_density_exact {n R : Nat} {f : Formula} {p : ExtendedResolution.Certificate}
    (checked : ExtendedResolution.verify f p=true) :
    ERSemanticDensity n f p R ↔ erDensityValue n f p≤R := by
  obtain ⟨_,h⟩ := ExtendedResolution.verify_exact.mp checked
  obtain ⟨out,run,_⟩ := (ResolutionProof.verify_iff _ _).mp h
  unfold ERSemanticDensity erDensityValue
  simp only [run,Option.some.injEq]
  constructor
  · rintro ⟨g,rfl,den⟩
    exact semantic_density_iff.mp den
  · intro den
    exact ⟨out,rfl,semantic_density_iff.mpr den⟩

/-- The lower bound can be stated with the actual finite measured
density of each accepted source proof, without an extra assumption. -/
theorem width_three_er_measured_tradeoff {q : Nat} (qp : 0<q) :
    let n := sparseFamilyDimension q
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedResolution.Certificate,
        ExtendedResolution.verify f p=true →
        2^q≤(f.length+4*p.records.length)*erDensityValue n f p+
          p.steps.length*semanticStepBudget n (erDensityValue n f p)+1 := by
  obtain ⟨f,bd,width,len,unsat,hard⟩ := width_three_er_sparse_tradeoff qp
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p checked
  exact hard p checked _ ((er_density_exact checked).mpr (Nat.le_refl _))


theorem semantic_budget_polynomial {n F G T R B : Nat} (pos : 1≤B)
    (nb : n+1≤B) (fb : F≤B) (gb : G≤B) (tb : T≤B) (rb : R≤B) :
    (F+4*G)*R+T*semanticStepBudget n R+1≤12*B^4 := by
  have b2 : B≤B*B := by simpa using Nat.mul_le_mul_left B pos
  have b3 : B*B≤B*B*B := by simpa using Nat.mul_le_mul_left (B*B) pos
  have b4 : B*B*B≤B*B*B*B := by simpa using Nat.mul_le_mul_left (B*B*B) pos
  have initial : (F+4*G)*R≤5*(B*B) := by
    have h := Nat.mul_le_mul (Nat.add_le_add fb (Nat.mul_le_mul_left 4 gb)) rb
    have e : (B+4*B)*B=5*(B*B) := by
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    exact e ▸ h
  have prod : semanticProductBudget n R≤2*(B*B*B) := by
    have h := Nat.mul_le_mul rb (Nat.add_le_add (Nat.mul_le_mul nb rb) (Nat.mul_le_mul rb rb))
    change semanticProductBudget n R≤B*(B*B+B*B) at h
    have e : B*(B*B+B*B)=2*(B*B*B) := by
      rw [Nat.mul_add,Nat.two_mul]
      ac_rfl
    exact e ▸ h
  have step : semanticStepBudget n R≤5*(B*B*B) := by
    have a := Nat.mul_le_mul_left 2 prod
    have b := Nat.le_trans rb (Nat.le_trans b2 b3)
    unfold semanticStepBudget
    rw [show 5*(B*B*B)=2*(2*(B*B*B))+B*B*B by omega]
    omega
  have time := Nat.mul_le_mul tb step
  have te : B*(5*(B*B*B))=5*(B*B*B*B) := by ac_rfl
  rw [te] at time
  have i := Nat.le_trans initial (Nat.mul_le_mul_left 5 (Nat.le_trans b3 b4))
  have one := Nat.le_trans pos (Nat.le_trans b2 (Nat.le_trans b3 b4))
  rw [show B^4=B*B*B*B by simp [Nat.pow_succ]]
  omega

/-- No single polynomial can simultaneously bound extension-record
count, resolution-step count and the measured density for every
width-three UNSAT instance. Separate polynomial caps can be dominated
by a single common cap. This is not unrestricted ER non-boundedness. -/
theorem er_no_joint_polynomial (coef degree : Nat) :
    ∃ n f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedResolution.Certificate,
        ExtendedResolution.verify f p=true →
        let L := coef*((formulaCode f).length+1)^degree
        L<p.records.length ∨ L<p.steps.length ∨ L<erDensityValue n f p := by
  obtain ⟨n,f,bd,width,len,unsat,_,_,hard⟩ :=
    explicit_sparse_no_polynomial (12*(coef+1)^4) (4*(degree+1))
  refine ⟨n,f,bd,width,len,unsat,?_⟩
  intro p checked
  dsimp only
  apply Classical.byContradiction
  intro no
  have g : p.records.length≤coef*((formulaCode f).length+1)^degree := by omega
  have t : p.steps.length≤coef*((formulaCode f).length+1)^degree := by omega
  have r : erDensityValue n f p≤coef*((formulaCode f).length+1)^degree := by omega
  let N := (formulaCode f).length+1
  let B := (coef+1)*N^(degree+1)
  have count := ResolutionProof.clause_count_encoded f
  have ns : n≤(formulaCode f).length := by omega
  have Np : 1≤N := by simp [N]
  have one : 1≤N^degree := Nat.one_le_pow _ _ Np
  have bN : N≤B := by
    unfold B
    rw [Nat.pow_succ]
    have e := Nat.mul_le_mul (show 1≤coef+1 by omega) (Nat.mul_le_mul_right N one)
    simpa using e
  have cap : coef*((formulaCode f).length+1)^degree≤B := by
    change coef*N^degree≤_
    unfold B
    rw [Nat.pow_succ]
    apply Nat.mul_le_mul (by omega)
    simpa using Nat.mul_le_mul_left (N^degree) Np
  obtain ⟨rows,trace,size⟩ := er_semantic_trace bd ns checked
    ((er_density_exact checked).mpr (Nat.le_refl _))
  have big := semantic_budget_polynomial (n := n) (F := f.length)
    (G := p.records.length) (T := p.steps.length) (R := erDensityValue n f p) (B := B)
    (Nat.le_trans Np bN) (Nat.le_trans (by simp [N]; omega) bN)
    (Nat.le_trans (by simp [N]; omega) bN)
    (Nat.le_trans g cap) (Nat.le_trans t cap) (Nat.le_trans r cap)
  have eq : 12*B^4=(12*(coef+1)^4)*N^(4*(degree+1)) := by
    unfold B
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc,Nat.mul_comm (degree+1) 4]
  rw [eq] at big
  have impossible := hard n n rows bd trace
  exact Nat.not_lt_of_ge (Nat.le_trans size big) impossible

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
