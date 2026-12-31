import PvsNP.AffineFourierCoordinateGreedy

/-! Eliminate constant affine literals before Gaussian clause
normalization. A satisfied clause is discarded immediately; a
false literal is removed. The empty false clause is retained. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def foldClause : List FormLiteral → Option (List FormLiteral)
  | [] => some []
  | l::ls =>
    if constantForm l.1 then
      if l.1.2==l.2 then none else foldClause ls
    else (foldClause ls).map (l::·)

def foldFormula (f : FormCNF) : FormCNF := f.filterMap foldClause

def clauseResult (c : Option (List FormLiteral)) (a : Bits) : Bool :=
  match c with
  | none => true
  | some d => formClauseTest d a

theorem fold_clause_exact (c : List FormLiteral) (a : Bits) :
    clauseResult (foldClause c) a=formClauseTest c a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [foldClause]
    split
    next e =>
      have h := constant_form_eval e a
      change evalForm l.1 a=l.1.2 at h
      change _=(evalForm l.1 a==l.2 || formClauseTest ls a)
      rw [h]
      split
      next yes => simp [yes,clauseResult]
      next no => simp [Bool.eq_false_iff.mpr no,ih]
    next no =>
      cases e : foldClause ls with
      | none =>
        rw [e] at ih
        change true=(evalForm l.1 a==l.2 || formClauseTest ls a)
        rw [←ih]
        simp [clauseResult]
      | some d =>
        rw [e] at ih
        change (evalForm l.1 a==l.2 || formClauseTest d a)=
          (evalForm l.1 a==l.2 || formClauseTest ls a)
        rw [←ih]
        rfl

theorem fold_clause_sub {c d : List FormLiteral} (e : foldClause c=some d) :
    d.Sublist c := by
  induction c generalizing d with
  | nil => cases e; exact List.Sublist.slnil
  | cons l ls ih =>
    simp only [foldClause] at e
    split at e
    next yes =>
      split at e
      · contradiction
      · exact (ih e).cons _
    next no =>
      cases q : foldClause ls with
      | none => simp [q] at e
      | some tail =>
        simp only [q,Option.map_some,Option.some.injEq] at e
        subst d
        exact (ih q).cons_cons _

theorem fold_formula_exact (f : FormCNF) (a : Bits) :
    testForms (foldFormula f) a=testForms f a := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    have h := fold_clause_exact c a
    unfold foldFormula
    rw [List.filterMap_cons]
    cases e : foldClause c with
    | none =>
      rw [e] at h
      change testForms (foldFormula f) a=(formClauseTest c a && testForms f a)
      rw [←h,ih]
      rfl
    | some d =>
      rw [e] at h
      change (formClauseTest d a && testForms (foldFormula f) a)=
        (formClauseTest c a && testForms f a)
      rw [←h,ih]
      rfl

theorem fold_formula_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    FormBounded n (foldFormula f) := by
  intro c hc l hl
  obtain ⟨d,hd,e⟩ := List.mem_filterMap.mp hc
  exact hf d hd l ((fold_clause_sub e).subset hl)

theorem fold_formula_length (f : FormCNF) : (foldFormula f).length≤f.length :=
  List.length_filterMap_le _ _

end PvsNP.CNF.Affine.Fourier
