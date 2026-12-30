import PvsNP.BooleanWide
import PvsNP.BooleanHitting
import PvsNP.SignedComponents
import PvsNP.DominanceLower

open PvsNP.CNF
open DecisionDiagram DecisionDiagram.Branching
open BooleanPolynomial
open DecisionDiagram.Branching.CoverTable (compile)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def trial (n : Nat) (f : Formula) : IO Unit := do
  let p := normalize (cnfPoly n f)
  let ws := ParityProjection.words n
  unless ws.all (fun w => eval w p==indicator (check w f)) do
    throw (IO.userError "Boolean polynomial mismatch")
  let sat := ws.any (fun w => check w f)
  unless (!p.isEmpty)==sat do throw (IO.userError "normal form SAT mismatch")
  for x in [-2,0,1,2,3] do
    let xs := (List.range n).map fun i => x+(Int.ofNat i)%3
    let ref := interpolate xs (fun w => indicator (check w f))
    unless evalAt xs p==ref &&
      weightedSigned f.length (compile f (List.range n)) xs==ref do
      throw (IO.userError "weighted extension mismatch")
  IO.println s!"vars={n} clauses={f.length} monomials={p.length} SAT={sat}"

def main : IO Unit := do
  trial 0 []
  trial 0 [[]]
  trial 1 CoverTable.opposed
  trial 1 [[⟨0,true⟩,⟨0,false⟩]]
  trial 2 [[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩]]
  trial 3 [[⟨0,true⟩,⟨2,false⟩],[⟨1,true⟩,⟨2,true⟩]]
  trial 4 (graphFormula (Grid.edges 2))
  for n in [1,2,4,6,8] do
    let f := wideFormula n
    trial n f
    unless (normalize (cnfPoly n f)).length+1==2^n do
      throw (IO.userError "wide clause support count mismatch")
  let n := 200
  let xs : List Int := List.replicate n 3
  let f := wideFormula n
  let answer := weightedSigned f.length (compile f (List.range n)) xs
  unless answer==1-(-2:Int)^n do throw (IO.userError "wide weighted mismatch")
  IO.println s!"wide n={n}: two event products, value={answer}; no polynomial expansion"
  for (k,g) in [(2,wideFormula 2),(1,CoverTable.opposed),(3,wideFormula 3)] do
    let m := 2*k+1
    let z := weightedZeroCount k m g
    let sat := (ParityProjection.words k).any (fun w => check w g)
    unless (if sat then m*z≤k*m^k else z==m^k) do
      throw (IO.userError "grid bound mismatch")
    IO.println s!"grid variables={k} side={m} zeros={z}/{m^k} SAT={sat}"
