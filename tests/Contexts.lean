import PvsNP.Contexts.Capacity

set_option autoImplicit false
open PvsNP PvsNP.CNF PvsNP.Contexts

namespace ContextChecks

example : (front [true,true,false,true,false]).count = 2 := by decide
example : (front [true,true,false,true,false]).rest = [true,false] := by decide
example : (front [true,true,true]).more = false := by decide
example : (front [false]).more = true := by decide
example : (front [false]).rest = [] := by decide
example : weave [[false],[true]] [[true],[true,false],[false]] =
    [true,false,true,false,true,false] := by decide
example : weave [[],[],[true]] [[false],[true]] = [false,true,true] := by decide

-- As a fresh prefix a zero already makes acceptance impossible.
-- As the sign of a literal it can distinguish two internal contexts.
example : ¬ Equivalent [false] [true] := by
  let u := [true]
  let z := [false,false,false] ++ clauseCode [⟨0,true⟩]
  have yes : LanguageOfCNF (u ++ [true] ++ z) := by
    apply (language_iff_sat [[⟨0,true⟩],[⟨0,true⟩]]).mpr
    exact ⟨fun _ => true,by simp⟩
  intro h
  have no := (language_iff_sat [[⟨0,false⟩],[⟨0,true⟩]]).mp ((h u z).mpr yes)
  obtain ⟨a,bad⟩ := no
  simp at bad

example : ¬ Equivalent [] [false] := by
  intro h
  have yes : LanguageOfCNF [] := (language_iff_sat []).mpr ⟨fun _ => true,by simp⟩
  obtain ⟨_,bad⟩ := (language_iff_sat [[]]).mp ((h [] []).mp yes)
  simpa using bad [] (List.mem_cons_self ..)

end ContextChecks
