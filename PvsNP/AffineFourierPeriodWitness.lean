import PvsNP.AffineFourierPeriodGenerators

/-! A single SAT solver call yields a concrete original-coordinate
counterexample to a claimed period, or proves that no mismatch
exists. The interface separates correctness from solver cost. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem period_instance_decode {n : Nat} {k w : Bits} {f : FormCNF}
    (hw : w.length=f.length+n) (yes : testForms (periodInstance k f) w=true) :
    let a := w.drop f.length
    a.length=n ∧ testForms f a=true ∧ testForms f (addBits a k)=false := by
  let g := translateFormula k f
  let s := w.take f.length
  let a := w.drop f.length
  have hs : s.length=g.length := by simp [s,hw,g,translate_formula_length]
  have ha : a.length=n := by simp [a,hw]
  have e : s++a=w := List.take_append_drop _ _
  change testForms (implicationInstance f g) w=true at yes
  rw [←e,implication_instance_exact hs,Bool.and_eq_true,Bool.and_eq_true] at yes
  have bad := selected_false_witness.mp ⟨s,hs,yes.1.2,yes.2⟩
  rw [show g=translateFormula k f from rfl,translate_formula_exact] at bad
  exact ⟨ha,yes.1.1,bad⟩

theorem count_zero_unsat {n : Nat} {f : FormCNF} (hf : FormBounded n f)
    (h : countForms n [] f=0) :
    ∀ w : Bits,w.length=n → testForms f w=false := by
  rw [count_forms_exact (by intro r hr; contradiction) hf] at h
  intro w hw
  cases e : testForms f w with
  | false => rfl
  | true =>
    have hm : w∈accepted n [] f := by
      apply List.mem_filter.mpr
      exact ⟨by rw [←hw]; exact InterfaceTable.mem_words w,by simp [systemTest,e]⟩
    have nil : accepted n [] f=[] := List.length_eq_zero_iff.mp h
    rw [nil] at hm
    contradiction

def nonperiodWitness (solve : Nat → FormCNF → Solved) (n : Nat) (k : Bits) (f : FormCNF) : Option Bits :=
  (solve (f.length+n) (periodInstance k f)).witness.map (fun w => w.drop f.length)

theorem nonperiod_witness_exact {n : Nat} {f : FormCNF} {k : Bits}
    (hf : FormBounded n f) (hk : k.length=n)
    (solve : Nat → FormCNF → Solved)
    (correct : ∀ n f,FormBounded n f → (solve n f).Correct n [] f) :
    (∀ a,nonperiodWitness solve n k f=some a →
      a.length=n ∧ testForms f a=true ∧ testForms f (addBits a k)=false) ∧
    (nonperiodWitness solve n k f=none ↔ SemanticPeriod n f k) := by
  have h := correct (f.length+n) (periodInstance k f) (period_instance_bounded hf k)
  let z := solve (f.length+n) (periodInstance k f)
  change z.Correct (f.length+n) [] (periodInstance k f) at h
  constructor
  · intro a ha
    change z.witness.map (fun w => w.drop f.length)=some a at ha
    cases e : z.witness with
    | none => simp [e] at ha
    | some w =>
      have ⟨hw,_,yes⟩ := h.2.1 w e
      simp [e] at ha
      rw [←ha]
      exact period_instance_decode hw yes
  · change z.witness.map (fun w => w.drop f.length)=none ↔ SemanticPeriod n f k
    cases e : z.witness with
    | none =>
      have zero := h.2.2.mp e
      have no := count_zero_unsat (period_instance_bounded hf k) (h.1 ▸ zero)
      constructor
      · intro _
        apply Classical.byContradiction
        intro bad
        obtain ⟨w,hw,yes⟩ := (period_instance_sat hk).mpr bad
        rw [no w hw] at yes
        contradiction
      · intro _
        simp
    | some w =>
      obtain ⟨hw,_,yes⟩ := h.2.1 w e
      have bad := (period_instance_sat hk).mp ⟨w,hw,yes⟩
      simp [bad]

def checkedNonperiod (triple : Bool) (n : Nat) (k : Bits) (f : FormCNF) : Option Bits :=
  nonperiodWitness (quotientSolve triple) n k f

theorem checked_nonperiod_exact {n : Nat} {f : FormCNF} {k : Bits}
    (hf : FormBounded n f) (hk : k.length=n) (triple : Bool) :
    (∀ a,checkedNonperiod triple n k f=some a →
      a.length=n ∧ testForms f a=true ∧ testForms f (addBits a k)=false) ∧
    (checkedNonperiod triple n k f=none ↔ SemanticPeriod n f k) :=
  nonperiod_witness_exact hf hk (quotientSolve triple) (fun _ _ h => quotient_solve_correct h triple)

end PvsNP.CNF.Affine.Fourier
