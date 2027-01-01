import PvsNP.ResolutionNormalizationProof

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.NormalizationTest
open PvsNP.CircuitCNF (constraints WellFormed)
open ParityProjection (words value)

def xorPlan : List (List Nat) := [[1,2,2],[1]]
def xorGates := planGates true 3 ([2,1,2]::xorPlan)
def xorDB := constraints 3 xorGates

theorem xorMoves : MovePlan true [2,1,2] xorPlan [1] :=
  ⟨FactorMove.exchange [] [2] 2 1,⟨FactorMove.cancel [1] [] 2 rfl,rfl⟩⟩

/-- Full proof, not just agreement of truth tables. -/
example : EqProof xorDB 6 12 ((blockMoveCost 3+transCost)*2) :=
  move_plan_proof (u := 3) (L := 3) xorMoves (Nat.le_refl _) (fun _ h => h)

example : planLastOutput 3 [2,1,2] xorPlan+1=3+xorGates.length := by decide

def andPlan : List (List Nat) := [[1,2,2],[1,2]]
def otherPlan : List (List Nat) := [[1,2]]
def andGates := planGates false 3 ([2,1,2]::andPlan)
def otherGates := planGates false (3+andGates.length) ([2,1]::otherPlan)
def bothGates := andGates++otherGates
def andDB := constraints 3 bothGates

theorem andMoves : MovePlan false [2,1,2] andPlan [1,2] :=
  ⟨FactorMove.exchange [] [2] 2 1,⟨FactorMove.duplicate [1] [] 2 rfl,rfl⟩⟩
theorem otherMoves : MovePlan false [2,1] otherPlan [1,2] :=
  ⟨FactorMove.exchange [] [] 2 1,rfl⟩

/-- Two independent allocations, neither original output is shared. -/
example : EqProof andDB 6 16 (compareCost 3 2) := by
  apply compare_plans (u := 3) (v := 3+andGates.length) andMoves otherMoves
  · decide
  · decide
  · decide
  · intro c hc
    unfold andDB bothGates
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_left _ hc
  · intro c hc
    unfold andDB bothGates
    rw [ExtendedResolution.constraints_append]
    exact List.mem_append_right _ hc

example : ∃ left right,
    MovePlan false [2,1,2] left (normalizeFactors false [2,1,2]) ∧
    MovePlan false [2,1] right (normalizeFactors false [2,1]) ∧
    let gs := planGates false 3 ([2,1,2]::left)
    let v := 3+gs.length
    let hs := planGates false v ([2,1]::right)
    WellFormed 3 (gs++hs) ∧
    (gs++hs).length≤(1+3)*(3^2+3+1)+(1+2)*(2^2+2+1) ∧
    EqProof (constraints 3 (gs++hs)) (blockOutput 3 [2,1,2])
      (blockOutput v [2,1]) (compareCost 3 2) := by
  apply allocated_compare_proof
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl|rfl <;> decide
  · intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> decide
  · decide

example : EqProof (constraints 0 (planGates true 0 [[]])) 0 0 0 :=
  move_plan_proof (p := true) (u := 0) (L := 0) (xs := []) (ys := []) (states := [])
    rfl (Nat.le_refl _) (fun _ h => h)

def main : IO Unit := do
  unless xorGates.length==10 && bothGates.length==17 do
    throw (IO.userError "gate counts")
  unless planLastOutput 3 [2,1,2] xorPlan==12 &&
      planLastOutput 3 [2,1,2] andPlan==13 &&
      planLastOutput (3+andGates.length) [2,1] otherPlan==19 do
    throw (IO.userError "last allocated output")
  for a in words 3 do
    let x := PvsNP.CircuitCNF.run 3 (value a) xorGates
    let y := PvsNP.CircuitCNF.run 3 (value a) bothGates
    unless x 6==x 12 && x 12==value a 1 &&
      y 6==y 13 && y 16==y 19 && y 6==y 16 &&
      y 19==(value a 1 && value a 2) do
      throw (IO.userError "normalization output")
  IO.println "Kernel-checked full numbered XOR normalization (10 gates), independent AND comparison (17 gates), general allocation and empty-word cases."
  IO.println "All 16 concrete circuit assignment checks passed."

end PvsNP.CNF.ResolutionProof.NormalizationTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.NormalizationTest.main
