import PvsNP.EliminationCleanup

/-! Measure actual unsimplified formula output; the exponential lower
    bound is independently established by the kernel. -/
open PvsNP.CNF.ParityProjection

def main (args : List String) : IO Unit := do
  let some s := args.head? | throw (IO.userError "expected maximum input count")
  let some n := s.toNat? | throw (IO.userError "invalid input count")
  for i in List.range n do
    let k := i+1
    let raw := if k≤6 then toString (projected k).length else "skipped"
    IO.println s!"inputs={k}, extended={(extended k).length}, raw={raw}, cleaned={(cleanProjected k).length}, lower={2^i}"
