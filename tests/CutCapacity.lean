import PvsNP.CutCapacity.Sharp

/-! Distinguishing contexts, clause invariance and partial literals. -/
set_option autoImplicit false
open PvsNP PvsNP.CNF PvsNP.CutCapacity

namespace CutCapacityChecks

def a : Clause := [⟨0,true⟩,⟨2,false⟩,⟨3,true⟩]
def b : Clause := [⟨2,false⟩,⟨0,true⟩,⟨3,true⟩]
def c : Clause := [⟨0,true⟩,⟨2,false⟩,⟨3,false⟩]

example : token 2 a = token 2 b := by decide
example : token 2 a ≠ token 2 c := by decide
example : token 2 [] ≠ token 2 [⟨0,false⟩] := by decide
example : token 2 [⟨0,false⟩] = token 2 [⟨0,false⟩,⟨0,false⟩] := by decide

example (z w : Bits) :
    scan w (.boundary .fresh) 0 (a.flatMap litCode ++ z) =
      scan w (.boundary .fresh) 0 (b.flatMap litCode ++ z) := by
  apply current_agree
  intro l
  simp [a,b,or_left_comm]

example (w z : Bits) :
    scan w (.boundary .fresh) 0 ([⟨0,true⟩,⟨0,true⟩].flatMap litCode ++ z) =
      scan w (.boundary .fresh) 0 ([⟨0,true⟩].flatMap litCode ++ z) :=
  current_agree (by intro l; simp) _ _

example : (litCode ⟨200,true⟩).take 8 = (litCode ⟨8,true⟩).take 8 := by decide
example : (litCode ⟨3,false⟩).take 8 = [true,false,true,true,true,false,true,true] := by decide

-- Empty input is accepted. An empty clause is unsatisfied under every continuation.
example : Distinguished [] [false] := by
  refine ⟨[],fun eq => ?_⟩
  have yes : LanguageOfCNF [] := (language_iff_sat []).mpr ⟨fun _ => false, by simp⟩
  obtain ⟨_,bad⟩ := (language_iff_sat [[]]).mp (eq.mp yes)
  simpa using bad [] (List.mem_cons_self ..)

example : ¬ Live [false] := by
  rintro ⟨z,w,_,h⟩
  simp [scan,command,satisfied] at h

end CutCapacityChecks
