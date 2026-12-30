import PvsNP.ResidueEarly
import PvsNP.BooleanWide
import PvsNP.DominanceLower

open PvsNP.CNF
open BooleanPolynomial (cubeCount countModulus wideFormula)
open BooleanPolynomial.ModulusCover (smallModulus)
open ResidueTable

def blockWord (w : PvsNP.Bits) : Clause :=
  (List.range w.length).map fun i => ⟨i,!(w[i]?.getD false)⟩

def checkTrial (n : Nat) (f : Formula) : IO Unit := do
  let c := cubeCount n f
  for i in List.range (n+1) do
    let p := smallModulus n i
    unless count p n f==c%p && countSlim p n f==c%p &&
      countSplit p n f==c%p && adaptiveCount p n f==c%p && earlyCount p n f==c%p do
      throw (IO.userError s!"count mismatch n={n} modulus={p}")
  unless sat n f==(c>0) && satSlim n f==(c>0) &&
    satSplit n f==(c>0) && adaptiveSAT n f==(c>0) && earlySAT n f==(c>0) do
    throw (IO.userError "decision mismatch")
  IO.println s!"vars={n} clauses={f.length} exact count={c}, all five contractions agree"

def rankFormula : Formula :=
  let guards := (List.range 4).flatMap fun i =>
    [[⟨i,false⟩,⟨4,true⟩,⟨5,true⟩],[⟨i,false⟩,⟨4,false⟩,⟨5,false⟩]]
  guards ++ [blockWord [true,true,true,true],blockWord [false,false,false,true]]

def constantFormula : Formula :=
  let guards := (List.range 5).flatMap fun i =>
    [[⟨i,false⟩,⟨5,true⟩],[⟨i,false⟩,⟨6,true⟩]]
  guards ++ (((ParityProjection.words 5).drop 1).take 14).map blockWord

def boundaryTable (p : Int) (f : Formula) (k : Nat) (s : List Nat) : Factor :=
  let fs := eliminate p (List.range k) (ResidueTable.compile f)
  tabulate s (modProduct p fs)

def star (n : Nat) : Formula :=
  (List.range n).map fun i => [⟨0,true⟩,⟨i+1,true⟩]

def path (n : Nat) : Formula :=
  (List.range n).map fun i => [⟨i,true⟩,⟨i+1,true⟩]

def opposed (n : Nat) : Formula :=
  (List.range n).map (fun i => [⟨i,true⟩]) ++ (List.range n).map (fun i => [⟨i,false⟩])

def greedyStats (p : Int) (n : Nat) (f : Formula) : Nat × Int := Id.run do
  let mut xs := List.range n
  let mut fs := ResidueTable.compile f
  let mut peak := 0
  for _ in List.range n do
    match xs with
    | [] => pure ()
    | x::tail =>
      let b := bestVar fs x tail
      peak := max peak (width b fs)
      fs := stepSplit p b fs
      xs := xs.erase b
  return (peak,modProduct p fs (fun _ => false))

def main : IO Unit := do
  checkTrial 0 []
  checkTrial 0 [[]]
  checkTrial 1 [[⟨0,true⟩],[⟨0,false⟩]]
  checkTrial 3 [[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩,⟨2,true⟩]]
  checkTrial 4 (DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges 2))
  checkTrial 6 rankFormula
  checkTrial 7 constantFormula
  let t := boundaryTable 15 rankFormula 4 [4,5]
  let exactT := boundaryTable 257 rankFormula 4 [4,5]
  unless t.rows.map Prod.snd==[1,14,14,1] && exactT.rows.map Prod.snd==[1,14,14,1] do
    throw (IO.userError "rank table mismatch")
  unless (shrink t).scope.length==2 && (factorize 15 t).all (fun f => f.scope.length≤1) &&
    (factorize 257 exactT).any (fun f => f.scope.length==2) do
    throw (IO.userError "rank split mismatch")
  IO.println s!"connected rank example: rows={t.rows.map Prod.snd}, mod15 factor scopes={(factorize 15 t).map Factor.scope}, mod257 scopes={(factorize 257 exactT).map Factor.scope}"
  let t := boundaryTable 17 constantFormula 5 [5,6]
  let exactT := boundaryTable 257 constantFormula 5 [5,6]
  unless t.rows.map Prod.snd==[1,1,1,1] && exactT.rows.map Prod.snd==[1,1,1,18] &&
    (shrink t).scope.isEmpty && (shrink exactT).scope.length==2 do
    throw (IO.userError "modular-only scope drop mismatch")
  IO.println s!"connected constant example: mod17 rows={t.rows.map Prod.snd}, exact rows={exactT.rows.map Prod.snd}, mod17 scope={(shrink t).scope}"
  let f := star 8
  let expected := 2^8+1
  unless count 23 9 f==expected%23 do throw (IO.userError "star direct mismatch")
  let (w,c) := greedyStats 23 9 f
  unless w==1 && c==expected%23 do throw (IO.userError "star adaptive mismatch")
  IO.println s!"star8: natural initial boundary={width 0 (ResidueTable.compile f)}, greedy peak={w}, count={expected}"
  let f := star 100
  let p := smallModulus 101 0
  let (w,c) := greedyStats p 101 f
  unless w==1 && c==((2:Int)^100+1)%p do throw (IO.userError "large star mismatch")
  IO.println s!"star100: natural initial boundary={width 0 (ResidueTable.compile f)}, greedy peak={w}, residue={c}, p={p}"
  let f := path 100
  let p := smallModulus 101 0
  unless countSplit p 101 f==1500520536206896083277%p do throw (IO.userError "long path mismatch")
  IO.println s!"path100: residue={countSplit p 101 f}, p={p}"
  let f := opposed 100
  unless countSplit 203 100 f==0 do throw (IO.userError "opposed block mismatch")
  IO.println "100 positive units followed by 100 negative units: exact residue zero without midpoint expansion"
  let c := (wideFormula 2000).headD []
  unless (clauseFactor c).rows.isEmpty && (clauseFactor c).scope.length==2000 do
    throw (IO.userError "wide input clause was expanded")
  IO.println "2,000-variable wide clause representation: zero explicit rows (projection not attempted)"
  let blocked := [[]] ++ [c]
  unless earlyCount 4003 2000 blocked==0 do throw (IO.userError "constant-zero shortcut mismatch")
  IO.println "empty clause plus wide 2,000-variable clause: early modular zero, no wide projection"
