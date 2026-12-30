import PvsNP.Sparse.Linear

/-! Concrete checks for blank runs, window extension, and genuine occupancy. -/
set_option autoImplicit false
open PvsNP PvsNP.TimeSpace PvsNP.Trimmed PvsNP.Sparse

namespace SparseChecks

example : (List.range 7).map offset = [0,-1,1,-2,2,-3,3] := by decide
example : rice 0 2 = [true,true,false] := by decide
example : rice 2 6 = [true,false,false,true] := by decide
example : runs 0 [none,none,some true,none,none,some false,none] =
    [(2,true),(2,false)] := by decide
example : pack 4 (runs 0 (List.replicate 60 none)) = [false] := by decide

def separated : Config 1 where
  state := 0
  head := 100
  work z := if z = 98 then some false else if z = 105 then some true else none

example : support separated 1 = [] := by decide
example : support separated 2 = [98] := by decide
example : support separated 9 = [98,105] := by decide
example : runs 0 (tape (mark 9 separated)) = [(3,false),(6,true)] := by decide
example : candidate 2 (mark 9 separated) = candidate 2 (mark 5 separated) := by decide
example : (candidate 2 (mark 9 separated)).length ≤ price 1 2 5 2 := by decide
example : (candidate 2 (mark 9 separated)).length = 16 := by decide

/-- Write a false symbol, move away, write a true symbol, then
    erase the false one. The head crosses boundary 1 twice. -/
def eraser : Machine where
  q := 5
  start := 0
  transition s _ _ _ :=
    if s = 0 then .step 1 (some false) .right .stay .right
    else if s = 1 then .step 2 (some true) .stay .stay .left
    else if s = 2 then .step 3 none .left .stay .right
    else if s = 3 then .step 4 none .stay .stay .stay
    else .halt false

example : (List.range 8).map (ink eraser []) = [0,1,2,1,0,0,0,0] := by decide
example : times eraser [] [1] 20 = [1,3] := by decide
example : hit eraser [] 20 (fun i => decide (0 < ink eraser [] i)) 1 = true := by decide
example : hit eraser [] 20 (fun i => decide (1 < ink eraser [] i)) 1 = false := by decide

end SparseChecks
