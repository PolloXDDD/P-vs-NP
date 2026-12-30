import PvsNP.InterfaceCNF
import PvsNP.ParityExtension
import PvsNP.LocalObstruction

open PvsNP.CNF
open InterfaceTable

def report (name : String) (f : Formula) (order : List Nat) : IO Unit := do
  let ts := compile f
  let answer := all (eliminate order ts) (fun _ => false)
  let width := measuredWidth order ts
  let count := probes order ts
  IO.println s!"{name}: clauses={f.length} order={order.length} width={width} probes≤{count} SAT={answer}"

def main : IO Unit := do
  for n in [8,32,128,512] do
    report s!"cycle-{n}" (LocalObstruction.full n) (List.range (n+1))
    report s!"parity-{n}" (ParityProjection.extended n) (List.range (2*n+1))
  for n in [4,8,12] do
    report s!"clique-{n}" (completePositive n) (List.range n)
