import PvsNP.GraphDegree

open PvsNP.CNF
open DecisionDiagram

def grid (n : Nat) : List Edge :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      (if j+1<n then [(i*n+j,i*n+j+1)] else []) ++
      (if i+1<n then [(i*n+j,(i+1)*n+j)] else [])

def crossing (es : List Edge) (pre : List Nat) : List Edge :=
  es.filterMap fun (x,y) =>
    if pre.contains x && !(pre.contains y) then some (x,y)
    else if pre.contains y && !(pre.contains x) then some (y,x)
    else none

def report (n : Nat) (name : String) (pre : List Nat) : IO Unit := do
  let es := grid n
  let cs := crossing es pre
  let ms := greedy (conflicts es) cs.length cs
  let maxConflict := cs.foldl (fun k e => max k ((cs.filter (conflicts es e)).length)) 0
  IO.println s!"grid={n}x{n} cut={name} edges={es.length} crossing={cs.length} max_conflict={maxConflict} selected={ms.length} lower={2^ms.length}"

def main : IO Unit := do
  for n in List.range 6 do
    let ws := ParityProjection.words n
    let ok := ws.all fun a => ws.all fun b =>
      eval pairDiagram (interleave a b)==decide (a=b)
    unless ok do throw (IO.userError "interleaved equality mismatch")
    IO.println s!"equality-{n}: checked {ws.length*ws.length} pairs"
  unless (ParityProjection.words 10).all (fun w =>
    eval parityDiagram w==(!(ParityProjection.parity w))) do
      throw (IO.userError "parity mismatch")
  IO.println "parity-10: checked 1024 words"
  for n in [4,8] do
    report n "row-half" (List.range (n*n/2))
    report n "checkerboard" ((List.range (n*n)).filter fun i => (i/n+i%n)%2==0)
