import PvsNP.AffineFourierPeriodIrreducible
import PvsNP.AffineFourierMemoRepeat

/-! A family of syntactically large formulas whose semantic rank
is exactly one, independent of the auxiliary literal masks. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def pairedClauses (u : FormLiteral) : List FormLiteral → FormCNF
  | [] => []
  | l::ls => [u,l]::[u,(l.1,!l.2)]::pairedClauses u ls

theorem paired_clause_test (u l : FormLiteral) (ls : List FormLiteral) (a : Bits) :
    testForms (pairedClauses u (l::ls)) a=testForms [[u]] a := by
  induction ls generalizing l with
  | nil =>
    simp only [pairedClauses,testForms,List.all_cons,List.all_nil,List.any_cons,List.any_nil,Bool.or_false,Bool.and_true]
    cases evalForm u.1 a <;> cases u.2 <;> cases evalForm l.1 a <;> cases l.2 <;> decide
  | cons q qs ih =>
    change testForms ([u,l]::[u,(l.1,!l.2)]::pairedClauses u (q::qs)) a=testForms [[u]] a
    change ((evalForm u.1 a==u.2 || (evalForm l.1 a==l.2 || false)) &&
      ((evalForm u.1 a==u.2 || (evalForm l.1 a== !l.2 || false)) &&
        testForms (pairedClauses u (q::qs)) a))=_
    rw [ih q]
    simp only [testForms,List.all_cons,List.all_nil,List.any_cons,List.any_nil,Bool.or_false,Bool.and_true]
    cases evalForm u.1 a <;> cases u.2 <;> cases evalForm l.1 a <;> cases l.2 <;> decide

theorem paired_clauses_bounded {n : Nat} {u : FormLiteral} {ls : List FormLiteral}
    (hu : u.1.1.length≤n) (hl : ∀ l∈ls,l.1.1.length≤n) :
    FormBounded n (pairedClauses u ls) := by
  induction ls with
  | nil => intro c hc; contradiction
  | cons l ls ih =>
    intro c hc x hx
    simp only [pairedClauses,List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · simp at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hl x (by simp)
    · simp at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hl l (by simp)
    · exact ih (fun q hq => hl q (by simp [hq])) c hc x hx

theorem first_unit_semantic_rank (n : Nat) :
    semanticRank (n+1) [unitClause [true]]=1 := by
  have le := semantic_rank_le_observable (first_unit_bounded n)
  rw [first_unit_rank] at le
  have ne : semanticRank (n+1) [unitClause [true]]≠0 := by
    intro h
    have e := (semantic_rank_zero_iff (first_unit_bounded n)).mp h
      (false::List.replicate n false) (true::List.replicate n false) (by simp) (by simp)
    simp [testForms,unitClause,evalForm,dot] at e
  omega

theorem paired_first_unit_rank (n : Nat) (l : FormLiteral) (ls : List FormLiteral)
    (h : ∀ q∈l::ls,q.1.1.length≤n+1) :
    semanticRank (n+1) (pairedClauses (([true],false),false) (l::ls))=1 := by
  have e := semantic_rank_congr (paired_clauses_bounded (by simp) h) (first_unit_bounded n)
    (fun a _ => paired_clause_test _ l ls a)
  rw [e,first_unit_semantic_rank]

end PvsNP.CNF.Affine.Fourier
