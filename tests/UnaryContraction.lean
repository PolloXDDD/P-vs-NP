import PvsNP.UnaryUnique
import PvsNP.BooleanWide
import PvsNP.DominanceLower

open PvsNP.CNF
open BooleanPolynomial (cubeCount countModulus wideFormula)
open BooleanPolynomial.ModulusCover (smallModulus)
open UnaryWeight

def trial (n : Nat) (f : Formula) : IO Unit := do
  let c := cubeCount n f
  for i in List.range (n+1) do
    let p := smallModulus n i
    unless count p n f==c%p && adaptiveCount p n f==c%p do throw (IO.userError "weighted residue mismatch")
  unless sat n f==(c>0) && adaptiveSAT n f==(c>0) do throw (IO.userError "weighted SAT mismatch")
  IO.println s!"vars={n} clauses={f.length} #SAT={c}: all weighted residues agree"

def hubTriples (n : Nat) : Formula := hubFormula n

def stats (p : Int) (n : Nat) (f : Formula) : Nat × Nat × Int := Id.run do
  let mut fs := UnaryWeight.compile f
  let mut peak := 0
  let mut width := 0
  for x in List.range n do
    let r := project p x (bucket x fs)
    peak := max peak r.length
    for t in r do width := max width t.1.length
    fs := Factor.sum r::outside x fs
  return (peak,width,factorModProduct p fs (fun _ => false))

def cubeStats (p : Int) (n : Nat) (f : Formula) : Nat × Int := Id.run do
  let mut fs := RankCube.compile f
  let mut peak := 0
  for x in List.range n do
    let r := RankCube.project p x (RankCube.bucket x fs)
    peak := max peak r.length
    fs := RankCube.Factor.sum r::RankCube.outside x fs
  return (peak,RankCube.modProduct p fs (fun _ => false))

def clique (n : Nat) : Formula :=
  (List.range n).flatMap fun i => ((List.range n).filter (fun j => i<j)).map
    fun j => [⟨i,true⟩,⟨j,true⟩]

def path (n : Nat) : Formula :=
  (List.range n).map fun i => [⟨i,true⟩,⟨i+1,true⟩]

def main : IO Unit := do
  trial 0 []
  trial 0 [[]]
  trial 1 [[⟨0,true⟩],[⟨0,false⟩]]
  trial 1 [[⟨0,true⟩,⟨0,false⟩]]
  trial 1 [[⟨0,true⟩,⟨0,true⟩]]
  trial 4 [[⟨0,true⟩,⟨1,false⟩,⟨3,true⟩],[⟨1,true⟩,⟨2,true⟩],[⟨2,false⟩]]
  trial 4 (DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges 2))
  trial 5 (hubTriples 2)
  let s : Sum := [([],1),([posWeight 0],1)]
  let t := compress 15 s
  unless t.length==1 && modProduct 15 t.head!.1 (fun _ => false)==1 &&
    modProduct 15 t.head!.1 (fun _ => true)==2 do
    throw (IO.userError "unary pooling mismatch")
  IO.println s!"1+indicator(x) mod15: {repr t}"
  for n in [2,4,6,8] do
    let p := countModulus (2*n+1)
    let f := hubTriples n
    let (cp,c) := cubeStats p (2*n+1) f
    let (wp,wc,answer) := stats p (2*n+1) f
    unless c==(3:Int)^n+(4:Int)^n && answer==c && wp≤2 do
      throw (IO.userError "hub triples mismatch")
    IO.println s!"hub triples n={n}: vars={2*n+1}, cube peak={cp}, weighted peak={wp}, support={wc}, count={answer}"
  let n := 100
  let p := countModulus (2*n+1)
  let (wp,wc,c) := stats p (2*n+1) (hubTriples n)
  unless c==(3:Int)^n+(4:Int)^n && wp≤2 do throw (IO.userError "hub100 mismatch")
  IO.println s!"hub triples n={n}: vars={2*n+1}, weighted peak={wp}, support={wc}, count={c}"
  let p := countModulus 101
  let (wp,wc,c) := stats p 101 (path 100)
  unless c==1500520536206896083277 do throw (IO.userError "path mismatch")
  IO.println s!"path100: weighted peak={wp}, support={wc}, count={c}"
  let (wp,wc,c) := stats (countModulus 32) 32 (clique 32)
  unless c==33 do throw (IO.userError "clique mismatch")
  IO.println s!"clique32: weighted peak={wp}, support={wc}, count={c}"
  let (wp,wc,c) := stats (countModulus 500) 500 (wideFormula 500)
  unless c==(2:Int)^500-1 do throw (IO.userError "wide mismatch")
  IO.println s!"wide500: weighted peak={wp}, support={wc}, exact count=2^500-1"
  for side in [2,3,4,5,6] do
    let n := side*side
    let p := countModulus n
    let f := DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges side)
    let (cp,c) := cubeStats p n f
    let (wp,wc,answer) := stats p n f
    unless c==answer do throw (IO.userError "grid comparison mismatch")
    IO.println s!"grid{side}: cube peak={cp}, weighted peak={wp}, support={wc}, count={answer}"

  let n := 100
  let p := countModulus (2*n+1)
  let residual := hubResidual p (hubPairs n)
  unless residual.length≤2 && modValue p residual (fun _ => false)==(2:Int)^n+1 &&
    modValue p residual (fun _ => true)==(2:Int)^(n+1) do
    throw (IO.userError "symbolic hub residual mismatch")
  IO.println s!"hub100 exact symbolic midpoint representation: {residual.length} terms"
  let n := 500
  let p := smallModulus (2*n+1) 0
  let (wp,wc,c) := stats p (2*n+1) (hubTriples n)
  unless c==((3:Int)^n+(4:Int)^n)%p && wp≤2 do throw (IO.userError "hub500 mismatch")
  IO.println s!"hub500: vars={2*n+1}, weighted peak={wp}, support={wc}, p={p}, residue={c}"
  let f : Formula := [[]] ++ [((List.range 2000).map fun i => (⟨i,true⟩ : Literal))]
  unless adaptiveCount 4003 2000 f==0 do throw (IO.userError "early zero mismatch")
  IO.println "empty clause plus 2000-variable wide clause: adaptive zero"
