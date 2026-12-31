import PvsNP.AffineFourierRoot

open PvsNP PvsNP.CNF ParityProjection Affine
namespace F
export PvsNP.CNF.Affine.Fourier (ClauseTree treeCount treeZero balancedTree groupedTree fastGreedyTree groupedGreedy pairChain unitSeeds zeroUnits measureFast pairedRootCount cutRank degree cachedCount cachedInputTrace streamCount restrictionClauses mass)
end F

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def mask (n i : Nat) : Bits := (List.range n).map (· == i)
def rotateMask (n i : Nat) : Bits :=
  (List.range n).map (fun j => j==i || (i>0 && j==i-1))
def literal (n i : Nat) (rot : Bool) : FormLiteral :=
  ((if rot then rotateMask n i else mask n i,false),true)

def hub (n m : Nat) (rot : Bool) : FormCNF :=
  (List.range m).map fun j => [literal n 0 rot,literal n (j+1) rot]

def grid (side : Nat) (rot : Bool) : FormCNF :=
  let n := side*side
  (List.range n).flatMap fun i =>
    (if i%side+1<side then [[literal n i rot,literal n (i+1) rot]] else [])++
    (if i+side<n then [[literal n i rot,literal n (i+side) rot]] else [])

def randomForms (seed n m : Nat) : FormCNF := Id.run do
  let mut state := seed
  let mut f := []
  for j in List.range m do
    let mut c := []
    for _ in List.range (1+(seed+j)%4) do
      let mut ms := []
      for _ in List.range n do
        state := (1664525*state+1013904223)%4294967296
        ms := ((state/65536)%2==1)::ms
      state := (1664525*state+1013904223)%4294967296
      c := ((ms,false),(state/65536)%2==1)::c
    f := c::f
  return f

def stats (n : Nat) (t : Fourier.ClauseTree) (ranks : Bool) (want : Int) : IO (Nat × Nat × Nat × Nat) := do
  let result := F.measureFast n [] t
  let coefficient := BooleanPolynomial.coefficient (List.replicate n false) result.state
  let count := ((2:Int)^n*coefficient)/((2:Int)^F.degree t.flatten)
  unless count==want do throw (IO.userError s!"tree count: {count} != {want}")
  let mut peak := 0
  let mut rank := 0
  let mut raw := 0
  let mut checks := 0
  for x in result.records do
    peak := max peak x.state.length
    raw := raw+x.rawProducts
    checks := checks+x.keyChecks
    unless F.mass x.state≤2^(F.degree x.inside+x.inside.length) do throw (IO.userError "mass bound")
    if ranks then
      let r := F.cutRank n [] x.inside x.outside
      unless x.state.length≤2^r do throw (IO.userError "rank bound")
      rank := max rank r
  return (peak,rank,raw,checks)

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut nodeChecks := 0
  let mut maxPeak := 0
  for seed in List.range 100 do
    let n := 2+seed%5
    let f := randomForms (seed+119) n (1+seed%8)
    let rs : System := if seed%4==0 then [(mask n 0,seed%2==0)] else []
    let input := F.restrictionClauses rs++f
    let want := Int.ofNat ((words n).filter fun a => systemTest rs a && testForms f a).length
    if want>0 then sat := sat+1 else unsat := unsat+1
    for t in [F.balancedTree input,F.groupedTree input] do
      let (p,_,_,_) ← stats n t (seed<25) want
      maxPeak := max maxPeak p
      nodeChecks := nodeChecks+t.nodes

    if seed<3 then
      let t := F.fastGreedyTree n input
      let (_,_,_,_) ← stats n t true want

    unless F.streamCount n rs f==want do throw (IO.userError "stream reference")
    if seed%20==19 then say s!"random checked {seed+1}/100"
  say s!"random 100 SAT={sat}, UNSAT={unsat}, balanced/grouped nodes={nodeChecks}, maximum peak={maxPeak}, greedy cases=3"
  for n in [4,8,10] do
    let u := F.zeroUnits n
    let f := u++u
    let t := F.balancedTree f
    if n==4 then
      let (bp,br,bc,bk) ← stats n t true 1
      say s!"duplicate n={n}: balanced peak/rank/raw/checks={bp}/{br}/{bc}/{bk}"
    else if n==8 then
      unless F.pairedRootCount n t==1 do throw (IO.userError "paired root count")
      say s!"duplicate n={n}: balanced direct root pairing #SAT=1 (full root convolution not constructed)"
    let (gp,gr,gc,gk) ← stats n (F.groupedTree f) true 1
    let (pp,pr,pc,pk) ← stats n (F.pairChain (F.unitSeeds n)) true 1
    unless gp≤2 && pp≤2 && pc≤4*(4*n+1) && pk≤16*(4*n+1) do
      throw (IO.userError "paired tree width/work")
    say s!"duplicate n={n}: grouped peak/rank/raw/checks={gp}/{gr}/{gc}/{gk}; pair chain={pp}/{pr}/{pc}/{pk}"
    if n≤4 then
      let (rp,rr,rc,rk) ← stats n (F.fastGreedyTree n f) true 1
      say s!"duplicate n={n}: greedy={rp}/{rr}/{rc}/{rk}"
  for side in [3,4] do
    for rot in [false,true] do
      let n := side*side
      let f := grid side rot
      let want : Int := if side==3 then 63 else 1234
      let (p,r,c,k) ← stats n (F.balancedTree f) true want
      let lin := (F.cachedInputTrace n [] f |>.map List.length).foldl max 0
      say s!"grid {side} rotated={rot}: linear peak={lin}, balanced peak/rank/raw/checks={p}/{r}/{c}/{k}, #SAT={want}"
  let n := 33
  let f := hub n (n-1) true
  let want : Int := 2^(n-1)+1
  let (p,_,c,k) ← stats n (F.balancedTree f) false want
  unless p≤2 do throw (IO.userError "hub tree")
  say s!"rotated hub n={n}: balanced peak={p}, raw={c}, checks={k}, #SAT={want}"
  let n := 32
  let t := F.pairChain (F.unitSeeds n)
  let (p,_,c,k) ← stats n t false 1
  unless p≤2 && c≤4*(4*n+1) && k≤16*(4*n+1) do throw (IO.userError "wide pair tree")
  say s!"paired n={n} two-copy units: peak={p}, raw={c}, checks={k}, #SAT=1"
  say "All tree contraction tests passed."
