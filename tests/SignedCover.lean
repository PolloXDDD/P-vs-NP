import PvsNP.SignedComponents
import PvsNP.DominanceLower

open PvsNP.CNF
open DecisionDiagram DecisionDiagram.Branching CoverTable Signed

def examples : List Formula :=
  [[],[[]],opposed,[[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩]],
    [[⟨0,false⟩,⟨0,true⟩]],[[⟨2,true⟩],[⟨2,false⟩]],
    [[⟨0,true⟩],[⟨2,false⟩]],[[⟨0,true⟩,⟨1,true⟩],[⟨2,true⟩,⟨3,true⟩]]]

def trial (f : Formula) : IO Unit := do
  let order := scope f
  let rows := compile f order
  let direct := modelCount f.length rows
  let algebraic := algebraicCount f.length rows
  let (fast,visits) := fastStats f.length rows (fullDomains rows)
  let parts := components f
  let pieceCount := (parts.map countPiece).prod
  unless direct==algebraic && direct==fast && direct==pieceCount &&
      solvePieces f==decide (0<direct) && independent parts do
    throw (IO.userError "count/decomposition mismatch")
  IO.println s!"vars={order.length} clauses={f.length} #SAT={direct} signed-leaves={2^f.length} visited={visits} pieces={parts.length}"

def main : IO Unit := do
  for f in examples do trial f
  for n in [2,3] do trial (graphFormula (Grid.edges n))
  for n in [1,2,4,6] do trial (pairFormula (List.range n))
  for n in [4,8,12] do trial (List.replicate n [⟨0,true⟩])
  let f : Formula := [[⟨0,true⟩,⟨1,true⟩]]
  let g : Formula := [[⟨2,true⟩,⟨3,true⟩]]
  let p := [0,1]
  let q := [2,3]
  unless fastCount (f++g).length (compile (f++g) (p++q)) ==
    fastCount f.length (compile f p)*fastCount g.length (compile g q) do
    throw (IO.userError "factor mismatch")
  -- A large disjoint family; verify the short-circuit solver without
  -- enumerating all assignments or all clause subsets.
  let big := pairFormula (List.range 100)
  unless (components big).length==100 && independent (components big) &&
    !solvePieces big do
    throw (IO.userError "large component mismatch")
  IO.println "100 opposed pairs: 100 independent pieces, UNSAT"
  let many := (List.range 100).map (fun i => [⟨i,true⟩])
  unless (components many).length==100 && solvePieces many do
    throw (IO.userError "large SAT component mismatch")
  IO.println "100 positive singletons: 100 independent pieces, SAT"
