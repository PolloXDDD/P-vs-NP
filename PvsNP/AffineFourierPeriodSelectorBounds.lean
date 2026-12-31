import PvsNP.AffineFourierPeriodSelector

/-! Exact output size of the single-instance reduction. With m clauses
and L literal occurrences, it uses m additional variables, m+L+1
clauses and 3L+m literal occurrences. This is a representation bound,
not yet a transition-count theorem for the input conversion. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem conditional_reject_length (m : Nat) (c : List FormLiteral) :
    (conditionalReject m c).length=c.length := by simp [conditionalReject]

theorem conditional_reject_degree (m : Nat) (c : List FormLiteral) :
    degree (conditionalReject m c)=2*c.length := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change 2+degree (conditionalReject m ls)=2*(ls.length+1)
    rw [ih]
    omega

theorem conditional_reject_bounded {m n : Nat} {c : List FormLiteral}
    (hc : ∀ l∈c,l.1.1.length≤n) : FormBounded (m+1+n) (conditionalReject m c) := by
  intro d hd l hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  simp at hl
  rcases hl with rfl | rfl
  · simp [headSelector]; omega
  · change (List.replicate (m+1) false++u.1.1).length≤m+1+n
    simp only [List.length_append,List.length_replicate]
    exact Nat.add_le_add_left (hc u hu) _

theorem selector_checks_length (g : FormCNF) :
    (selectorChecks g).length=degree g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    rw [selectorChecks,List.length_append,conditional_reject_length,prefix_formula_length,ih]
    rfl

theorem selector_checks_degree (g : FormCNF) :
    degree (selectorChecks g)=2*degree g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    rw [selectorChecks,degree_append,conditional_reject_degree,prefix_formula_degree,ih]
    change 2*c.length+2*degree g=2*(c.length+degree g)
    omega

theorem selector_checks_bounded {n : Nat} {g : FormCNF} (hg : FormBounded n g) :
    FormBounded (g.length+n) (selectorChecks g) := by
  induction g with
  | nil => intro c hc; contradiction
  | cons c g ih =>
    have h₁ := conditional_reject_bounded (m:=g.length) (hg c (by simp))
    have h₂ := prefix_formula_bounded (m:=1) (ih (fun d hd => hg d (by simp [hd])))
    rw [selectorChecks]
    apply bounded_cat h₁
    simpa [Nat.add_comm 1,Nat.add_assoc] using h₂

theorem implication_instance_bounded {n : Nat} {f g : FormCNF} (hf : FormBounded n f) (hg : FormBounded n g) :
    FormBounded (g.length+n) (implicationInstance f g) := by
  unfold implicationInstance
  refine bounded_cat (bounded_cat (prefix_formula_bounded hf) ?_) (selector_checks_bounded hg)
  intro c hc l hl
  simp at hc
  subst c
  exact Nat.le_trans (choice_clause_mask_bound hl) (Nat.le_add_right _ _)

theorem implication_instance_length (f g : FormCNF) :
    (implicationInstance f g).length=f.length+1+degree g := by
  simp [implicationInstance,prefix_formula_length,selector_checks_length]
  omega

theorem implication_instance_degree (f g : FormCNF) :
    degree (implicationInstance f g)=degree f+g.length+2*degree g := by
  rw [implicationInstance,degree_append,degree_append,prefix_formula_degree,selector_checks_degree]
  change degree f+(choiceClause g.length).length+2*degree g=_
  rw [choice_clause_length]

theorem period_instance_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) (k : Bits) :
    FormBounded (f.length+n) (periodInstance k f) := by
  have h := implication_instance_bounded hf (translate_formula_bounded hf k)
  simpa [periodInstance,translate_formula_length] using h

theorem period_instance_length (k : Bits) (f : FormCNF) :
    (periodInstance k f).length=f.length+degree f+1 := by
  rw [periodInstance,implication_instance_length,translate_formula_degree]
  omega

theorem period_instance_degree (k : Bits) (f : FormCNF) :
    degree (periodInstance k f)=3*degree f+f.length := by
  rw [periodInstance,implication_instance_degree,translate_formula_length,translate_formula_degree]
  omega

end PvsNP.CNF.Affine.Fourier
