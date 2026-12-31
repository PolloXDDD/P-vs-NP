import PvsNP.UnaryNormalizeBounds
import PvsNP.UnaryHubProjection
import PvsNP.BooleanWide

open PvsNP.CNF
open BooleanPolynomial (cubeCount countModulus)
open BooleanPolynomial.ModulusCover (smallModulus)
open UnaryWeight

def peaks (p : Int) (n : Nat) (f : Formula) : Nat × Nat × Int × Int := Id.run do
  let mut fs := UnaryWeight.compile f
  let mut gs := fs
  let mut peak := 0
  let mut projPeak := 0
  for x in List.range n do
    let r := UnaryWeight.project p x (bucket x fs)
    let s := Compression.project Compression.projective p x (bucket x gs)
    peak := max peak r.length
    projPeak := max projPeak s.length
    fs := Factor.sum r::outside x fs
    gs := Factor.sum s::outside x gs
  return (peak,projPeak,factorModProduct p fs (fun _ => false),factorModProduct p gs (fun _ => false))

def portfolioPeak (p : Int) (n : Nat) (f : Formula) : Nat × Int := Id.run do
  let mut fs := UnaryWeight.compile f
  let mut peak := 0
  for x in List.range n do
    let r := Compression.project Compression.portfolio p x (bucket x fs)
    peak := max peak r.length
    fs := Factor.sum r::outside x fs
  return (peak,factorModProduct p fs (fun _ => false))

def randomFormula (seed n m : Nat) : Formula := Id.run do
  let mut state := seed
  let mut f := []
  for _ in List.range m do
    let mut c := []
    for _ in List.range 3 do
      state := (1664525*state+1013904223)%4294967296
      let x := (state/65536)%n
      c := ⟨x,(state/256)%2==1⟩::c
    f := c::f
  return f

def main : IO Unit := do
  for p in List.range 30 |>.drop 2 do
    for u in List.range p do
      let actual := Projective.inverse p u
      let brute := (List.range p).any fun q => (q*u)%p==1
      unless actual.isSome==brute do throw (IO.userError "inverse existence mismatch")
      if let some q := actual then
        unless (q*u)%p==1 do throw (IO.userError "invalid inverse")
      for v in List.range p do
        let w : Weight := ⟨0,u,v⟩
        let (z,c) := Projective.normalizeWeight p w
        unless (c*z.lo)%p==u && (c*z.hi)%p==v do
          throw (IO.userError "invalid normalization")
        if p<13 && ((Projective.inverse p u).isSome || (Projective.inverse p v).isSome) then
          for k in List.range p do
            if (Projective.inverse p k).isSome then
              let r := (Projective.normalizeWeight p ⟨0,(k*u)%p,(k*v)%p⟩).1
              unless z==r do throw (IO.userError "unit scaling changed normal form")
  let p := (15:Int)
  let s : Sum := [([⟨0,2,4⟩,⟨1,1,0⟩],1),([⟨0,3,6⟩,⟨1,0,1⟩],1)]
  let base := compress p s
  let norm := Projective.compress p s
  unless base.length==2 && norm.length==1 do throw (IO.userError "proportional fusion not found")
  IO.println s!"Mixed unit/nonunit fusion mod15: {base.length} -> {norm.length}: {repr norm}"
  for side in [2,3,4,5,6,7,8] do
    let n := side*side
    let p := countModulus n
    let (a,b,c,d) := peaks p n (DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges side))
    unless c==d do throw (IO.userError "grid mismatch")
    if side≤6 then
      let (e,g) := portfolioPeak p n (DecisionDiagram.graphFormula (DecisionDiagram.Grid.edges side))
      unless g==d do throw (IO.userError "portfolio grid mismatch")
      IO.println s!"Grid{side}: old peak={a}, normalized peak={b}, portfolio peak={e}, count={d}"
    else IO.println s!"Grid{side}: old peak={a}, normalized peak={b}, count={d}"
  for n in [2,8,100] do
    let p := countModulus (2*n+1)
    let (a,b,c,d) := peaks p (2*n+1) (hubFormula n)
    unless c==d && d==(3:Int)^n+(4:Int)^n do throw (IO.userError "hub mismatch")
    IO.println s!"Hub{n}: old peak={a}, normalized peak={b}, count={d}"
  let mut satCases := 0
  let mut unsatCases := 0
  let mut improved := 0
  let mut worse := 0
  let mut equal := 0
  let mut portImproved := 0
  let mut portWorse := 0
  let mut portEqual := 0
  for seed in List.range 60 do
    let n := 7
    let f := randomFormula seed n (10+seed%25)
    let count := cubeCount n f
    if count>0 then satCases := satCases+1 else unsatCases := unsatCases+1
    for i in List.range (n+1) do
      let p := smallModulus n i
      let (a,b,c,d) := peaks p n f
      let (e,g) := portfolioPeak p n f
      unless c==d && d==count%p && g==d do throw (IO.userError "random mismatch")
      if e<a then portImproved := portImproved+1 else if e>a then portWorse := portWorse+1 else portEqual := portEqual+1
      if b<a then improved := improved+1 else if b>a then worse := worse+1 else equal := equal+1
    unless Compression.sat Compression.projective n f==(count>0) do throw (IO.userError "SAT mismatch")
  IO.println s!"Random: SAT={satCases}, UNSAT={unsatCases}; peak improved={improved}, worse={worse}, equal={equal}; portfolio improved={portImproved}, worse={portWorse}, equal={portEqual}"
