import PvsNP.AffineFourierPeriodWitness

/-! Both directions of the period/UNSAT reduction now reach the
ordinary CNF language. The gate construction has one new variable
and one new unit clause. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def ordinaryGate (f : Formula) : Formula :=
  [[⟨0,true⟩]]++f.map (List.map (fun l => ⟨l.index+1,l.positive⟩))

theorem ordinary_gate_test (f : Formula) (b : Bool) (a : Bits) :
    BooleanPolynomial.formulaSat (b::a) (ordinaryGate f)=
      (b && BooleanPolynomial.formulaSat a f) := by
  simp [ordinaryGate,BooleanPolynomial.formulaSat,BooleanPolynomial.clauseSat,BooleanPolynomial.litSat,
    List.all_map,List.any_map,Function.comp_def]
  rfl

theorem ordinary_gate_bounded {n : Nat} {f : Formula} (hf : BooleanPolynomial.Bounded n f) :
    BooleanPolynomial.Bounded (n+1) (ordinaryGate f) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hc | hc
  · simp at hc
    subst c
    simp at hl
    subst l
    simp
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    exact Nat.succ_lt_succ (hf d hd u hu)

def OrdinaryPeriod (n : Nat) (f : Formula) (k : Bits) : Prop :=
  k.length=n ∧ ∀ a : Bits,a.length=n →
    BooleanPolynomial.formulaSat (addBits a k) f=BooleanPolynomial.formulaSat a f

theorem ordinary_period_lift (n : Nat) (f : Formula) (k : Bits) :
    OrdinaryPeriod n f k ↔ SemanticPeriod n (liftOrdinary f) k := by
  simp [OrdinaryPeriod,SemanticPeriod,lift_ordinary_test]

theorem ordinary_gate_period_iff_unsat {n : Nat} {f : Formula} (hf : BooleanPolynomial.Bounded n f) :
    OrdinaryPeriod (n+1) (ordinaryGate f) (gateFlip n) ↔ ¬Satisfiable f := by
  rw [BooleanPolynomial.bounded_sat hf]
  constructor
  · intro h sat
    obtain ⟨a,ha,yes⟩ := sat
    have e := h.2 (false::a) (by simp [ha])
    rw [gate_flip_exact ha,ordinary_gate_test,ordinary_gate_test,yes] at e
    contradiction
  · intro h
    refine ⟨by simp [gateFlip],?_⟩
    intro w hw
    cases w with
    | nil => simp at hw
    | cons b a =>
      have ha : a.length=n := by simpa using hw
      have no : BooleanPolynomial.formulaSat a f=false := by
        cases e : BooleanPolynomial.formulaSat a f with
        | false => rfl
        | true => exact False.elim (h ⟨a,ha,e⟩)
      rw [gate_flip_exact ha,ordinary_gate_test,ordinary_gate_test,no]
      simp

theorem ordinary_period_language_iff {n : Nat} {k : Bits} {f : Formula}
    (hf : BooleanPolynomial.Bounded n f) (hk : k.length=n) :
    LanguageOfCNF (formulaCode (ordinaryPeriodInstance k f)) ↔ ¬OrdinaryPeriod n f k := by
  rw [ordinary_period_language hf hk]
  simp only [OrdinaryPeriod,hk,true_and]
  constructor
  · rintro ⟨a,ha,ne⟩ h
    exact ne (h a ha).symm
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a ha
    apply Classical.byContradiction
    intro ne
    exact no ⟨a,ha,Ne.symm ne⟩

theorem ordinary_gate_length (f : Formula) : (ordinaryGate f).length=f.length+1 := by simp [ordinaryGate]

theorem ordinary_gate_literals (f : Formula) : literalCount (ordinaryGate f)=literalCount f+1 := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [ordinaryGate,literalCount,List.singleton_append,List.flatten_cons,List.length_append,
      List.length_cons,List.map_cons,List.length_map] at *
    omega

theorem ordinary_gate_index_sum (f : Formula) :
    indexSum (ordinaryGate f)=indexSum f+literalCount f := by
  have e : ∀ c : Clause, ((c.map (fun l => (⟨l.index+1,l.positive⟩ : Literal))).map Literal.index).sum=
      (c.map Literal.index).sum+c.length := by
    intro c
    induction c with
    | nil => rfl
    | cons l c ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [ordinaryGate,indexSum,literalCount,List.singleton_append,List.flatten_cons,
      List.map_cons,List.map_append,List.sum_cons,List.sum_append,
      List.length_append,Nat.zero_add] at *
    rw [e]
    omega

theorem ordinary_gate_code_length (f : Formula) :
    (formulaCode (ordinaryGate f)).length=(formulaCode f).length+2*literalCount f+5 := by
  rw [formula_length,ordinary_gate_length,ordinary_gate_literals,ordinary_gate_index_sum,formula_length]
  omega

end PvsNP.CNF.Affine.Fourier
