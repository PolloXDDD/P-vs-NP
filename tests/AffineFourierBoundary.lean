import PvsNP.AffineFourierStream

open PvsNP PvsNP.CNF ParityProjection Affine
namespace F
export PvsNP.CNF.Affine.Fourier (cachedCount count projectedCount trace startState cutRank cutState mass degree zeroUnits wideState kernelStack cachedInputTrace streamCount restrictionClauses unitSeeds)
end F

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def mask (n i : Nat) : Bits := (List.range n).map (· == i)
def rotateMask (n i : Nat) : Bits :=
  (List.range n).map (fun j => j==i || (i>0 && j==i-1))
def literal (n i : Nat) (rotate : Bool) : FormLiteral :=
  ((if rotate then rotateMask n i else mask n i,false),true)

def hub (n m : Nat) (rotate : Bool) : FormCNF :=
  (List.range m).map fun j => [literal n 0 rotate,literal n (j+1) rotate]

def grid (side : Nat) (rotate : Bool) : FormCNF :=
  let n := side*side
  (List.range n).flatMap fun i =>
    (if i%side+1<side then [[literal n i rotate,literal n (i+1) rotate]] else [])++
    (if i+side<n then [[literal n i rotate,literal n (i+side) rotate]] else [])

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

def stats (n : Nat) (rs : System) (f : FormCNF) (ranks : Bool) : IO (Nat × Nat) := do
  let tr := F.cachedInputTrace n rs f
  let mut peak := 0
  let mut rank := 0
  for k in List.range (f.length+1) do
    let st := tr[k]?.getD []
    let before := f.take k
    let after := f.drop k
    let massBound := 2^(rs.length+F.degree before+before.length)
    unless F.mass st≤massBound do throw (IO.userError "mass bound")
    peak := max peak st.length
    if ranks then
      let r := F.cutRank n rs before after
      unless st.length≤2^r && r≤n do throw (IO.userError "rank bound")
      rank := max rank r
  return (peak,rank)

def main : IO Unit := do
  let mut checks := 0
  let mut maxRank := 0
  let mut maxPeak := 0
  for seed in List.range 100 do
    let n := 2+seed%5
    let f := randomForms (seed+119) n (1+seed%8)
    let rs : System := if seed%4==0 then [(mask n 0,seed%2==0)] else []
    let want := Int.ofNat ((words n).filter fun a => systemTest rs a && testForms f a).length
    unless F.cachedCount n rs f==want && F.projectedCount n rs f==want &&
      F.count n rs f==want && F.streamCount n rs f==want do throw (IO.userError "count failed")
    let (peak,rank) ← stats n rs f true
    maxRank := max maxRank rank
    maxPeak := max maxPeak peak
    checks := checks+f.length+1
  say s!"random 100, cut checks={checks}, largest peak={maxPeak}, largest rank={maxRank}"
  for n in [4,8,10] do
    let u := F.zeroUnits n
    let f := u++u
    let ordered := u.flatMap (fun c => [c,c])
    unless (F.wideState n).length==2^n && F.cachedCount n [] f==1 &&
      F.cachedCount n [] ordered==1 do throw (IO.userError "wide order count")
    let (p,r) ← stats n [] f true
    let (p',r') ← stats n [] ordered true
    unless p==2^n && r==n && p'==2 && r'==1 do throw (IO.userError "wide order width")
    say s!"duplicate units n={n}, separated peak/rank={p}/{r}, adjacent peak/rank={p'}/{r'}, #SAT=1"
  for side in [3,4] do
    for rotate in [false,true] do
      let n := side*side
      let f := grid side rotate
      let (p,r) ← stats n [] f true
      let count := F.cachedCount n [] f
      unless count==(if side==3 then 63 else 1234) do throw (IO.userError "grid count")
      say s!"grid side={side}, rotated={rotate}, peak={p}, boundary rank={r}, #SAT={count}"
  for rotate in [false,true] do
    let n := 128
    let f := hub n (n-1) rotate
    let expected : Int := 2^(n-1)+1
    unless F.cachedCount n [] f==expected do throw (IO.userError "wide hub count")
    let r := F.cutRank n [] (f.take 64) (f.drop 64)
    unless r==1 do throw (IO.userError "wide hub rank")
    let (p,_) ← stats n [] f false
    unless p==2 do throw (IO.userError "wide hub peak")
    say s!"hub n={n}, m={f.length}, rotated={rotate}, middle rank={r}, peak={p}, #SAT={expected}"
  let n := 128
  let rs : System := (F.unitSeeds n).map (fun s => (s,false))
  unless F.streamCount n rs []==1 do throw (IO.userError "streamed restrictions")
  let tr := F.cachedInputTrace n [] (F.restrictionClauses rs)
  let peak := (tr.map List.length).foldl max 0
  unless peak==1 do throw (IO.userError "restriction width")
  say s!"streamed restrictions n={n}, rows={rs.length}, peak={peak}, #SAT=1"
  say "All boundary rank, cached kernel and wide-order tests passed."
