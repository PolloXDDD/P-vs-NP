import PvsNP.AffineFourierPeriodBarrier

/-! Test a specified translation without expanding any spectrum.
The direction is an involution, so only one direction of Boolean
implication has to be tested. Each failed target clause gives a
single SAT query consisting of the source and complemented units. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def translateLiteral (k : Bits) (l : FormLiteral) : FormLiteral :=
  ((l.1.1,Bool.xor l.1.2 (dot l.1.1 k)),l.2)

def translateFormula (k : Bits) (f : FormCNF) : FormCNF :=
  f.map (List.map (translateLiteral k))

theorem translate_literal_exact (k a : Bits) (l : FormLiteral) :
    evalForm (translateLiteral k l).1 a=evalForm l.1 (addBits a k) := by
  simp only [translateLiteral,evalForm]
  rw [dot_symm l.1.1 (addBits a k),dot_add,dot_symm a l.1.1,dot_symm k l.1.1]
  cases l.1.2 <;> cases dot l.1.1 a <;> cases dot l.1.1 k <;> decide

theorem translate_formula_exact (k a : Bits) (f : FormCNF) :
    testForms (translateFormula k f) a=testForms f (addBits a k) := by
  have sign : ∀ l : FormLiteral,(translateLiteral k l).2=l.2 := fun _ => rfl
  simp [translateFormula,testForms,List.all_map,List.any_map,Function.comp_def,translate_literal_exact,sign]

theorem translate_formula_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) (k : Bits) :
    FormBounded n (translateFormula k f) := by
  intro c hc l hl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact hf d hd u hu

theorem translate_formula_length (k : Bits) (f : FormCNF) :
    (translateFormula k f).length=f.length := by simp [translateFormula]

theorem translate_formula_degree (k : Bits) (f : FormCNF) :
    degree (translateFormula k f)=degree f := by
  simp [degree,translateFormula,List.map_map,Function.comp_def]

def rejectClause (c : List FormLiteral) : FormCNF :=
  c.map fun l => [(l.1,!l.2)]

theorem reject_clause_exact (c : List FormLiteral) (a : Bits) :
    testForms (rejectClause c) a= !formClauseTest c a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change ((evalForm l.1 a== !l.2 || false) && testForms (rejectClause ls) a)=
      !(evalForm l.1 a==l.2 || formClauseTest ls a)
    rw [ih]
    cases l.2 <;> cases evalForm l.1 a <;> cases formClauseTest ls a <;> decide

theorem reject_clause_bounded {n : Nat} {c : List FormLiteral}
    (h : ∀ l∈c,l.1.1.length≤n) : FormBounded n (rejectClause c) := by
  intro d hd l hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
  simp at hl
  subst l
  exact h u hu

theorem reject_clause_length (c : List FormLiteral) :
    (rejectClause c).length=c.length := by simp [rejectClause]

theorem reject_clause_degree (c : List FormLiteral) :
    degree (rejectClause c)=c.length := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change 1+degree (rejectClause ls)=ls.length+1
    rw [ih,Nat.add_comm]

def implicationQueries (f g : FormCNF) : List FormCNF :=
  g.map fun c => f++rejectClause c

theorem implication_query_exact (f g : FormCNF) (a : Bits) :
    ((implicationQueries f g).any fun q => testForms q a)=
      (testForms f a && !testForms g a) := by
  induction g with
  | nil => simp [implicationQueries,testForms]
  | cons c cs ih =>
    change (testForms (f++rejectClause c) a || (implicationQueries f cs).any (fun q => testForms q a))=_
    rw [test_forms_append,reject_clause_exact,ih]
    change (testForms f a && !formClauseTest c a || testForms f a && !testForms cs a)=
      (testForms f a && !(formClauseTest c a && testForms cs a))
    cases testForms f a <;> cases formClauseTest c a <;> cases testForms cs a <;> decide

theorem implication_queries_bounded {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) :
    ∀ q∈implicationQueries f g,FormBounded n q := by
  intro q hq
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  exact bounded_cat hf (reject_clause_bounded (hg c hc))

def periodQueries (k : Bits) (f : FormCNF) : List FormCNF :=
  implicationQueries f (translateFormula k f)

theorem period_queries_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) (k : Bits) :
    ∀ q∈periodQueries k f,FormBounded n q :=
  implication_queries_bounded hf (translate_formula_bounded hf k)

theorem period_queries_exact (k a : Bits) (f : FormCNF) :
    ((periodQueries k f).any fun q => testForms q a)=
      (testForms f a && !testForms f (addBits a k)) := by
  rw [periodQueries,implication_query_exact,translate_formula_exact]

theorem period_iff_one_implication {n : Nat} {f : FormCNF} {k : Bits}
    (hk : k.length=n) :
    SemanticPeriod n f k ↔
    ∀ a : Bits,a.length=n → testForms f a=true → testForms f (addBits a k)=true := by
  constructor
  · intro h a ha sat
    rw [h.2 a ha,sat]
  · intro h
    refine ⟨hk,?_⟩
    intro a ha
    apply Bool.eq_iff_iff.mpr
    refine ⟨?_,h a ha⟩
    intro sat
    have len : (addBits a k).length=n := by rw [add_bits_length,ha,hk,Nat.max_self]
    have e := h (addBits a k) len sat
    rwa [xor_cancel_same (ha.trans hk.symm)] at e

theorem period_iff_queries_unsat {n : Nat} {f : FormCNF} {k : Bits} (hk : k.length=n) :
    SemanticPeriod n f k ↔
      ∀ q∈periodQueries k f,∀ a : Bits,a.length=n → testForms q a=false := by
  rw [period_iff_one_implication hk]
  constructor
  · intro h q hq a ha
    have e := period_queries_exact k a f
    cases s : testForms q a with
    | false => rfl
    | true =>
      have yes : (periodQueries k f).any (fun r => testForms r a)=true := List.any_eq_true.mpr ⟨q,hq,s⟩
      rw [e,Bool.and_eq_true] at yes
      have sat := h a ha yes.1
      simp [sat] at yes
  · intro h a ha sat
    have no : (periodQueries k f).any (fun q => testForms q a)=false := by
      apply List.any_eq_false.mpr
      intro q hq
      simp [h q hq a ha]
    rw [period_queries_exact,sat] at no
    simpa using no

theorem period_query_count (k : Bits) (f : FormCNF) :
    (periodQueries k f).length=f.length := by simp [periodQueries,implicationQueries,translateFormula]

theorem period_query_size {k : Bits} {f q : FormCNF} (h : q∈periodQueries k f) :
    ∃ c∈f,q.length=f.length+c.length ∧ degree q=degree f+c.length := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  refine ⟨c,hc,?_,?_⟩
  · rw [List.length_append,reject_clause_length,List.length_map]
  · rw [degree_append,reject_clause_degree,List.length_map]

end PvsNP.CNF.Affine.Fourier
