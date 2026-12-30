import PvsNP.SignedComponents

/-! A uniform exact pruning example: repeated positive unit clauses.
The raw signed expression has 2^m terms, but the guarded recursion
visits exactly 2m+1 nodes. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed

def repeatedRows (m : Nat) : List Row :=
  [(List.replicate m false,List.replicate m true)]

theorem repeated_cut (m : Nat) :
    (repeatedRows (m+1)).map cutRow=repeatedRows m := by
  simp [repeatedRows,cutRow,List.replicate_succ]

theorem repeated_restrict_full (m : Nat) :
    restrictDomains (repeatedRows (m+1)) [(true,true)]=[(true,false)] := by
  simp [repeatedRows,restrictDomains,restrictDomain,List.replicate_succ]

theorem repeated_restrict_fixed (m : Nat) :
    restrictDomains (repeatedRows (m+1)) [(true,false)]=[(true,false)] := by
  simp [repeatedRows,restrictDomains,restrictDomain,List.replicate_succ]

theorem repeated_fixed_stats (m : Nat) :
    fastStats m (repeatedRows m) [(true,false)]=(if m=0 then 1 else 0,1) := by
  cases m with
  | zero => rfl
  | succ m =>
    simp [fastStats,blocked,repeated_restrict_fixed]

theorem repeated_full_stats (m : Nat) :
    fastStats m (repeatedRows m) [(true,true)]=(if m=0 then 2 else 1,2*m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fastStats]
    simp only [blocked,List.any_cons,List.any_nil,Bool.not_true,Bool.false_and,
      Bool.or_false,Bool.false_eq_true,ite_false,repeated_restrict_full,
      Prod.mk.injEq,List.cons.injEq, and_false, false_and,
      repeated_cut,ih,repeated_fixed_stats]
    cases m <;> simp <;> omega

theorem repeated_compile (m : Nat) :
    compile (List.replicate m [⟨0,true⟩]) [0]=repeatedRows m := by
  simp [compile,vector,hitAt,repeatedRows]

theorem repeated_unit_count (m : Nat) :
    fastCount m (compile (List.replicate m [⟨0,true⟩]) [0])=
      if m=0 then 2 else 1 := by
  rw [repeated_compile,fastCount]
  change fast m (repeatedRows m) [(true,true)]=_
  rw [←stats_exact,repeated_full_stats]

end PvsNP.CNF.DecisionDiagram.Branching.CoverTable.Signed
