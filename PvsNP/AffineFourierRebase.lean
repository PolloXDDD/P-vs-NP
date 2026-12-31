import PvsNP.AffineFourierConstantFold

/-! Move the residual Boolean predicate into the free coordinates of
an affine feasible space. The change of variables preserves every
accepted assignment, not just satisfiability or a scalar count. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open DecisionDiagram.Branching.CoverTable.Signed
  (indicator total total_congr indicator_and)

def pullLiteral (s : Space) (l : FormLiteral) : FormLiteral :=
  let r := rowForm s l.1
  ((r.1,Bool.xor r.2 l.1.2),l.2)

def pullFormula (s : Space) (f : FormCNF) : FormCNF :=
  f.map fun c => c.map (pullLiteral s)

theorem pull_literal_exact (s : Space) (l : FormLiteral) (w : Bits) :
    evalForm (pullLiteral s l).1 w=evalForm l.1 (s.key.run w) := by
  have h := row_form_eval s l.1 w
  unfold pullLiteral
  change Bool.xor (Bool.xor (rowForm s l.1).2 l.1.2) (dot (rowForm s l.1).1 w)=_
  change _=Bool.xor l.1.2 (dot l.1.1 (s.key.run w))
  rw [←h]
  unfold evalForm
  cases (rowForm s l.1).2 <;> cases l.1.2 <;> cases dot (rowForm s l.1).1 w <;> rfl

theorem pull_formula_exact (s : Space) (f : FormCNF) (w : Bits) :
    testForms (pullFormula s f) w=testForms f (s.key.run w) := by
  have e : ∀ l : FormLiteral,(pullLiteral s l).2=l.2 := fun _ => rfl
  simp [pullFormula,testForms,List.all_map,List.any_map,Function.comp_def,pull_literal_exact,e]

theorem pull_formula_bounded {n : Nat} {s : Space} (hs : s.Valid n) (f : FormCNF) :
    FormBounded s.key.free (pullFormula s f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact row_form_bound hs u.1

theorem pull_formula_degree (s : Space) (f : FormCNF) :
    degree (pullFormula s f)=degree f := by
  simp [degree,pullFormula,List.map_map,Function.comp_def]

/-- New accepted assignments biject with the old accepted assignments
through the executable canonical seed map. -/
theorem pull_count_exact {n : Nat} {s : Space} (hs : s.Valid n)
    {f : FormCNF} (hf : FormBounded n f) :
    countForms s.key.free [] (pullFormula s f)=countForms n s.basis f := by
  rw [count_forms_exact (by intro r h; contradiction) (pull_formula_bounded hs f),
    count_forms_exact hs.1 hf]
  have e := kernel_seed_sum hs (fun a => indicator (testForms f a))
  simp only [←indicator_and,←pull_formula_exact] at e
  rw [total_filter_length,total_filter_length] at e
  have q : Int.ofNat (accepted n s.basis f).length=
      Int.ofNat (accepted s.key.free [] (pullFormula s f)).length := by
    simpa [accepted,systemTest] using e
  exact Int.ofNat.inj q.symm

theorem pull_witness_sound {n : Nat} {s : Space} {f : FormCNF} (hs : s.Valid n)
    {w : Bits} (hw : w.length=s.key.free) (h : testForms (pullFormula s f) w=true) :
    (s.key.run w).length=n ∧ systemTest s.basis (s.key.run w)=true ∧
      testForms f (s.key.run w)=true := by
  obtain ⟨len,m⟩ := key_run_model hs w hw
  exact ⟨len,(system_test_exact _ _).mpr m,(pull_formula_exact s f w).symm ▸ h⟩

theorem pull_witness_complete {n : Nat} {s : Space} {f : FormCNF} (hs : s.Valid n)
    {a : Bits} (ha : a.length=n) (hm : systemTest s.basis a=true)
    (hf : testForms f a=true) :
    ∃ w,w.length=s.key.free ∧ s.key.run w=a ∧ testForms (pullFormula s f) w=true := by
  obtain ⟨w,wl,e⟩ := space_covers hs ha ((system_test_exact _ _).mp hm)
  exact ⟨w,wl,e,by rw [pull_formula_exact,e,hf]⟩

def reducedFormula (n : Nat) (f : FormCNF) : FormCNF :=
  Union.clauses (Union.events n (foldFormula f))

theorem reduced_formula_exact {n : Nat} {f : FormCNF} (hf : FormBounded n f)
    {a : Bits} (ha : a.length=n) : testForms (reducedFormula n f) a=testForms f a := by
  rw [reducedFormula,Union.clauses_exact,Union.events_exact (fold_formula_bounded hf) ha,fold_formula_exact]
  simp

theorem reduced_formula_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    FormBounded n (reducedFormula n f) := Union.clauses_bounded (Union.events_valid (fold_formula_bounded hf))

theorem reduced_formula_length (n : Nat) (f : FormCNF) :
    (reducedFormula n f).length≤f.length := by
  have h := Nat.le_trans (maximal_events_length n (foldFormula f)) (fold_formula_length f)
  simpa [reducedFormula,Union.clauses,Union.events] using h

theorem reduced_formula_count {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    countForms n [] (reducedFormula n f)=countForms n [] f := by
  rw [count_forms_exact (by intro r h; contradiction) (reduced_formula_bounded hf),
    count_forms_exact (by intro r h; contradiction) hf]
  apply congrArg List.length
  apply List.filter_congr
  intro a ha
  simp [reduced_formula_exact hf (ParityProjection.word_length ha)]

end PvsNP.CNF.Affine.Fourier
