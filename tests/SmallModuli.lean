import PvsNP.SignedGroupResidueOps
import PvsNP.BooleanWide
import PvsNP.DominanceLower

open PvsNP.CNF
open DecisionDiagram DecisionDiagram.Branching CoverTable Signed
open BooleanPolynomial BooleanPolynomial.ModulusCover

def checkTrial (n : Nat) (f : Formula) : IO Unit := do
  let rs := compile f (List.range n)
  let c := cubeCount n f
  unless recoverCount n f==c do throw (IO.userError "large modulus recovery mismatch")
  unless groupedModCount (countModulus n) f.length rs==c do
    throw (IO.userError "large grouped modulus mismatch")
  for i in List.range (n+1) do
    let p := smallModulus n i
    unless smallWeightedCount n i f==c%p &&
      groupedModCount p f.length rs==c%p &&
      boundedModCount p f.length rs==c%p do
      throw (IO.userError "small residue mismatch")
  unless smallWeightedSAT n f==(c>0) && smallGroupedSAT n f==(c>0) &&
    boundedModSAT n f==(c>0) do throw (IO.userError "small moduli SAT mismatch")
  IO.println s!"n={n} m={f.length} #SAT={c}, {n+1} moduli agree"

def blockWord (w : PvsNP.Bits) : Clause :=
  (List.range w.length).map fun i => ⟨i,!(w[i]?.getD false)⟩

def pathFormula (n : Nat) : Formula :=
  (List.range n).map fun i => [⟨i,true⟩,⟨i+1,true⟩]

def unitsThenOr (n : Nat) : Formula :=
  (List.range n).map (fun i => [⟨i,true⟩]) ++ [wideClause n]

def peak (p : Int) (m : Nat) (rows : List Row) : Nat := Id.run do
  let mut s := modProject p (gInitial rows)
  let mut mx := s.length
  for _ in List.range m do
    s := modProject p (modAdvance p s)
    mx := max mx s.length
  return mx

def main : IO Unit := do
  checkTrial 0 []
  checkTrial 0 [[]]
  checkTrial 1 CoverTable.opposed
  checkTrial 1 [[⟨0,true⟩,⟨0,false⟩]]
  checkTrial 4 (graphFormula (Grid.edges 2))
  checkTrial 5 [[⟨0,true⟩,⟨2,false⟩],[⟨1,true⟩,⟨2,true⟩]]
  for n in [2,4,8] do checkTrial n (wideFormula n)
  let blind := (ParityProjection.words 4).take 5 |>.map blockWord
  checkTrial 4 blind
  unless cubeCount 4 blind==11 && smallWeightedCount 4 0 blind==0 &&
    smallWeightedCount 4 1 blind==11 && boundedModSAT 4 blind do
    throw (IO.userError "first modulus blind-spot regression")
  IO.println "first modulus 11 misses #SAT=11; second modulus 13 detects it"
  for n in [0,1,2,3,4,5,6,7,8,9,10,11,12] do
    for c in List.range (2^n+1) do
      unless ((List.range (n+1)).any (fun i => (c:Int)%smallModulus n i != 0))==(c != 0) do
        throw (IO.userError "integer detection mismatch")
  IO.println "checked all counts through 2^12 for each variable count 0..12"
  let n := 200
  let f := [wideClause n,(List.range n).map (fun i => ⟨i,false⟩)]
  let rs := compile f (List.range n)
  let c := (2:Int)^n-2
  unless recoverCount n f==c && boundedModCount (countModulus n) f.length rs==c do
    throw (IO.userError "large wide recovery mismatch")
  for i in [0,1,50,100,200] do
    let p := smallModulus n i
    unless smallWeightedCount n i f==c%p && boundedModCount p f.length rs==c%p do
      throw (IO.userError "large wide residue mismatch")
  IO.println s!"200-variable opposed wide clauses: #SAT={c}; sampled moduli 403..803 agree"
  let f := pathFormula 24
  let rs := compile f (List.range 25)
  let c := groupedProjectedCount f.length rs
  unless c==196418 do throw (IO.userError "path exact mismatch")
  for i in [0,1,12,24,25] do
    let p := smallModulus 25 i
    unless boundedModCount p f.length rs==c%p do throw (IO.userError "modular path mismatch")
  IO.println s!"24-edge path: #SAT={c}; moduli sampled 53..103 agree, peak={peak 53 f.length rs}"
  let f := unitsThenOr 12
  let rs := compile f (List.range 12)
  let peaks := (List.range 13).map fun i => peak (smallModulus 12 i) f.length rs
  unless (List.range 13).all (fun i => boundedModCount (smallModulus 12 i) f.length rs==1) do
    throw (IO.userError "unit suffix residue mismatch")
  IO.println s!"12 units then OR: #SAT=1, modular peaks={peaks}"
