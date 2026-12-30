import PvsNP.TimeSpace.Sequence

/-!
Small boundary checks. The main lower bounds quantify over every
machine and every sufficiently large length.
-/
set_option autoImplicit false
open PvsNP PvsNP.TimeSpace PvsNP.CNF

namespace CrossingChecks

def walk : Machine where
  q := 3
  start := 0
  transition state sym _ _ :=
    if state = 0 then .step 1 none .right .stay .stay
    else if state = 1 then
      if sym = some true then .step 2 none .left .stay .stay
      else .step 1 none .right .stay .stay
    else if sym = some true then .halt false
    else .step 2 none .left .stay .stay

def word : Bits := [true,false,false,true]
def path (t : Nat) :=
  (transcript walk word ⟨1,2⟩ 0 t).map (fun p => p.1.val)

example : path 2 = [] := by decide
example : path 3 = [1] := by decide
example : path 5 = [1] := by decide
example : path 6 = [1,2] := by decide
example : path 9 = [1,2] := by decide
example : walk.eval word [] 6 = none := by decide
example : walk.eval word [] 7 = some false := by decide

def a : Table := [[true],[false]]
def b : Table := [[true],[true]]

example : ¬ Satisfiable (half 1 false a ++ exclusive 1 ++ half 1 true a) :=
  fun sat => (pair_sat (by decide : a ∈ family 1) (by decide : a ∈ family 1)).mp sat rfl

example : Satisfiable (half 1 false a ++ exclusive 1 ++ half 1 true b) :=
  (pair_sat (by decide : a ∈ family 1) (by decide : b ∈ family 1)).mpr (by decide)

example : threshold = 6553600 := by decide
example : middle 10 threshold = 3276800 := by decide
example : stateCap 10 = 8 := by decide
example : margin 10 = 2560 := by decide

end CrossingChecks
