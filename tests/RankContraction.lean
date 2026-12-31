import PvsNP.RankInvariants
import PvsNP.BooleanWide
import PvsNP.DominanceLower

open PvsNP.CNF
open BooleanPolynomial (cubeCount countModulus wideFormula)
open BooleanPolynomial.ModulusCover (smallModulus)
open RankCube

def trial (n : Nat) (f : Formula) : IO Unit := do
  let c := cubeCount n f
  for i in List.range (n+1) do
    let p := smallModulus n i
    unless count p n f==c%p && adaptiveCount p n f==c%p do throw (IO.userError "rank count mismatch")
  unless sat n f==(c>0) && adaptiveSAT n f==(c>0) do throw (IO.userError "rank SAT mismatch")
  IO.println s!"n={n} clauses={f.length} #SAT={c}: rank residues agree"

def clique (n : Nat) : Formula :=
  (List.range n).flatMap fun i => ((List.range n).filter (fun j => i<j)).map
    fun j => [⟨i,true⟩,⟨j,true⟩]

def star (n : Nat) : Formula :=
  (List.range n).map fun i => [⟨0,true⟩,⟨i+1,true⟩]

def path (n : Nat) : Formula :=
  (List.range n).map fun i => [⟨i,true⟩,⟨i+1,true⟩]

def stats (p : Int) (n : Nat) (f : Formula) : Nat × Nat × Int := Id.run do
  let mut fs := RankCube.compile f
  let mut peak := 0
  let mut peakSupport := 0
  for x in List.range n do
    let r := project p x (bucket x fs)
    peak := max peak r.length
    for t in r do
      peakSupport := max peakSupport (t.1.pos.length+t.1.neg.length)
    fs := Factor.sum r::outside x fs
  return (peak,peakSupport,modProduct p fs (fun _ => false))

def main : IO Unit := do
  trial 0 []
  trial 0 [[]]
  trial 1 [[⟨0,true⟩],[⟨0,false⟩]]
  trial 1 [[⟨0,true⟩,⟨0,false⟩]]
  trial 1 [[⟨0,true⟩,⟨0,true⟩]]
  trial 4 [[⟨0,true⟩,⟨1,false⟩,⟨3,true⟩],[⟨1,true⟩,⟨2,true⟩],[⟨2,false⟩]]
  trial 4 (DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges 2))
  trial 5 (clique 5)
  trial 6 (star 5)
  for n in [4,8,16,32,64,100] do
    let p := smallModulus n 0
    let (peak,support,c) := stats p n (clique n)
    unless c==(n+1:Int)%p && peak≤2 do throw (IO.userError "clique rank mismatch")
    IO.println s!"clique n={n}: m={(clique n).length} peak terms={peak}, support={support}, count residue={c}"
  let n := 101
  let p := smallModulus n 0
  let (peak,support,c) := stats p n (star 100)
  unless peak≤2 && c==((2:Int)^100+1)%p do throw (IO.userError "star mismatch")
  IO.println s!"star100 hub first: peak terms={peak} support={support} residue={c}"
  let (peak,support,c) := stats p n (path 100)
  unless c==1500520536206896083277%p do throw (IO.userError "path mismatch")
  IO.println s!"path100: peak terms={peak} support={support} residue={c}"
  let n := 200
  let p := countModulus n
  let (peak,support,c) := stats p n (wideFormula n)
  unless c==(2:Int)^n-1 && peak≤2 do throw (IO.userError "wide clause mismatch")
  IO.println s!"wide n={n}: peak terms={peak} support={support} exact count={c}"
  let f := [((List.range n).map fun i => (⟨i,true⟩ : Literal)),
    ((List.range n).map fun i => (⟨i,false⟩ : Literal))]
  let (peak,support,c) := stats p n f
  unless c==(2:Int)^n-2 do throw (IO.userError "wide opposed mismatch")
  IO.println s!"two opposed wide clauses n={n}: peak terms={peak} support={support} exact count={c}"

  for side in [2,3,4] do
    let f := DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges side)
    let n := side*side
    let p := countModulus n
    let (peak,support,c) := stats p n f
    unless c==cubeCount n f do throw (IO.userError "grid count mismatch")
    IO.println s!"grid side={side}: peak terms={peak}, support={support}, integer count={c}"
  let n := 500
  let p := countModulus n
  let (peak,support,c) := stats p n (wideFormula n)
  unless c==(2:Int)^n-1 && peak≤2 do throw (IO.userError "wide n500 mismatch")
  IO.println s!"wide n={n}: peak terms={peak}, support={support}, exact count has {n} bits"
  let f : Formula := [[]] ++ [((List.range 2000).map fun i => (⟨i,true⟩ : Literal))]
  unless adaptiveCount 4003 2000 f==0 do throw (IO.userError "early contradiction mismatch")
  IO.println "empty clause + 2000-variable wide clause: adaptive zero"
  for (side,expected) in [(5,55447),(6,5598861),(7,1280128950),(8,660647962955),(9,770548397261707),(10,2030049051145980050)] do
    let f := DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges side)
    let n := side*side
    let (peak,support,c) := stats (countModulus n) n f
    unless c==expected do throw (IO.userError "grid row-DP reference mismatch")
    IO.println s!"grid side={side}: peak terms={peak}, support={support}, independently checked count={c}"
