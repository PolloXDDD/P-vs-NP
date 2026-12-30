import PvsNP.Trimmed.Deletion

/-! Check the exact transition convention independently of the large witnesses. -/
set_option autoImplicit false
open PvsNP PvsNP.TimeSpace PvsNP.Trimmed

namespace TrimmedChecks

/-- Move right twice, pause, then move left twice and halt. -/
def walk : Machine where
  q := 6
  start := 0
  transition s _ _ _ :=
    if s = 0 then .step 1 (some true) .right .stay .right
    else if s = 1 then .step 2 none .right .stay .right
    else if s = 2 then .step 3 none .stay .stay .left
    else if s = 3 then .step 4 none .left .stay .left
    else if s = 4 then .step 5 none .left .stay .stay
    else .halt false

example : walk.eval [] [] 5 = none := by decide
example : walk.eval [] [] 6 = some false := by decide
example : times walk [] [1,2] 0 = [] := by decide
example : times walk [] [1,2] 3 = [1,2] := by decide
example : times walk [] [1,2] 6 = [1,2,4,5] := by decide
example : times walk [] [1,2] 40 = [1,2,4,5] := by decide
example : times walk [] [2] 40 = [2,4] := by decide
example : times walk [] [1,1,1] 40 = [1,5] := by decide
example : times walk [] [] 40 = [] := by decide
example : times walk [] [0,3] 40 = [] := by decide

def costs (i : Nat) := if i = 2 then 1000 else 4

example : capped 7 costs (times walk [] [1,2] 40) = 19 := by decide
example : capped 7 costs (kept (· == 2) (times walk [] [1,2] 40)) = 12 := by decide
example : capped 7 costs (kept (· == 3) (times walk [] [1,2] 40)) = 19 := by decide
example : capped 7 costs (kept (fun _ => true) (times walk [] [1,2] 40)) = 0 := by decide
example : depth 10 = 5120 := by decide

-- One full charge per boundary realizes equality in the deletion bound.
example (E : Nat → Bool) :
    4 * (3 - ([1,2,3].filter E).length) ≤ capped 4 costs (kept E [1,2,3]) :=
  after_deletion (by decide) E

end TrimmedChecks
