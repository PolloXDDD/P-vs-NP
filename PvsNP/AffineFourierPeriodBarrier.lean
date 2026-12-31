import PvsNP.AffineFourierPeriodExamples

/-! A fixed-direction period test already encodes general
unsatisfiability. Add a fresh gating bit to a formula. The result
is invariant under flipping that bit exactly when the original
formula has no satisfying assignment. This is a direct construction,
not a complexity lower bound for arbitrary SAT algorithms. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def shiftGateLiteral (l : FormLiteral) : FormLiteral :=
  ((false::l.1.1,l.1.2),l.2)

def gateFormula (f : FormCNF) : FormCNF :=
  [[(([true],false),true)]] ++ f.map (List.map shiftGateLiteral)

def gateFlip (n : Nat) : Bits := true::List.replicate n false

theorem gate_formula_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    FormBounded (n+1) (gateFormula f) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hc | hc
  · simp at hc
    subst c
    simp at hl
    subst l
    simp
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    exact Nat.succ_le_succ (hf d hd u hu)

theorem gate_formula_test (f : FormCNF) (b : Bool) (a : Bits) :
    testForms (gateFormula f) (b::a)=(b && testForms f a) := by
  simp [gateFormula,testForms,List.all_map,List.any_map,Function.comp_def,shiftGateLiteral,evalForm,dot_cons,dot]

theorem xor_zero_right (a : Bits) : addBits a (List.replicate a.length false)=a := by
  induction a with
  | nil => rfl
  | cons b bs ih => simp [addBits,List.replicate_succ,ih]

theorem gate_flip_exact {n : Nat} {a : Bits} (ha : a.length=n) (b : Bool) :
    addBits (b::a) (gateFlip n)=(!b)::a := by
  rw [gateFlip,←ha]
  simp [addBits,xor_zero_right]

theorem gate_period_iff_unsat (n : Nat) (f : FormCNF) :
    SemanticPeriod (n+1) (gateFormula f) (gateFlip n) ↔
      ∀ a : Bits,a.length=n → testForms f a=false := by
  constructor
  · intro h a ha
    have e := h.2 (false::a) (by simp [ha])
    rw [gate_flip_exact ha,gate_formula_test,gate_formula_test] at e
    simpa using e
  · intro h
    refine ⟨by simp [gateFlip],?_⟩
    intro w hw
    cases w with
    | nil => simp at hw
    | cons b a =>
      have ha : a.length=n := by simpa using hw
      rw [gate_flip_exact ha,gate_formula_test,gate_formula_test,h a ha]
      simp

theorem gate_rank_zero_iff_unsat {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    semanticRank (n+1) (gateFormula f)=0 ↔ ∀ a : Bits,a.length=n → testForms f a=false := by
  rw [semantic_rank_zero_iff (gate_formula_bounded hf)]
  constructor
  · intro h a ha
    have e := h (true::a) (false::a) (by simp [ha]) (by simp [ha])
    simpa [gate_formula_test] using e
  · intro h a b ha hb
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        have hx : xs.length=n := by simpa using ha
        have hy : ys.length=n := by simpa using hb
        simp [gate_formula_test,h xs hx,h ys hy]

theorem gate_clause_count (f : FormCNF) : (gateFormula f).length=f.length+1 := by
  simp [gateFormula]

theorem gate_degree (f : FormCNF) : degree (gateFormula f)=degree f+1 := by
  simp [degree,gateFormula,List.map_map,Function.comp_def,Nat.add_comm]

end PvsNP.CNF.Affine.Fourier
