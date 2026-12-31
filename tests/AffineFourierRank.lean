import PvsNP.AffineFourierCoordinateGreedy

open PvsNP PvsNP.CNF ParityProjection Affine Fourier

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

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

def coordinateForms (seed n m : Nat) : FormCNF := Id.run do
  let mut state := seed
  let mut f := []
  for _ in List.range m do
    let mut c := []
    for _ in List.range (1+state%3) do
      state := (1664525*state+1013904223)%4294967296
      let s := (unitSeeds n)[state%n]!
      c := ((s,false),state%2==1)::c
    f := c::f
  return f

def main : IO Unit := do
  let mut cuts := 0
  for seed in List.range 120 do
    let n := 2+seed%9
    let f := randomForms (seed+129) n (1+seed%9)
    let rs : System := if seed%3==0 then [((unitSeeds n)[0]!,true)] else []
    for i in List.range (f.length+1) do
      let a := cutRank n rs (f.take i) (f.drop i)
      let b := primalCutRank n rs (f.take i) (f.drop i)
      unless a==b do throw (IO.userError "primal rank disagreement")
      cuts := cuts+1
  say s!"random affine: {cuts} cuts, including initial restrictions; every primal and dual rank agrees"
  let mut cc := 0
  for seed in List.range 60 do
    let n := 2+seed%10
    let f := coordinateForms (seed+777) n (2+seed%12)
    for i in List.range (f.length+1) do
      let a := f.take i
      let b := f.drop i
      let r := cutRank n [] a b
      let s := (sharedFlags (flags n a) (flags n b)).count true
      unless r==s do throw (IO.userError "coordinate rank")
      cc := cc+1
  say s!"ordinary coordinate clauses: {cc} cuts, every shared-coordinate count agrees"
  for seed in List.range 12 do
    let n := 3+seed%5
    let f := randomForms (300+seed) n (3+seed%6)
    let a := fastGreedyTree n f
    let b := primalGreedyTree n f
    unless reprStr a==reprStr b do throw (IO.userError "greedy choice disagreement")
    let cnt := Int.ofNat ((words n).filter (testForms f)).length
    unless treeCount n b==cnt do throw (IO.userError "count disagreement")
  say "12 greedy trees identical, all counts match exhaustive evaluation"
  for (n,m) in [(8,10),(16,12),(24,14)] do
    let f := randomForms 4091 n m
    let start ← IO.monoMsNow
    let a := fastGreedyTree n f
    let len := a.flatten.length
    unless len==m do throw (IO.userError "dual benchmark length")
    say s!"greedy n={n}, m={m}: dual tree has {len} leaves"
    let mid ← IO.monoMsNow
    let b := primalGreedyTree n f
    let len' := b.flatten.length
    unless len'==m do throw (IO.userError "primal benchmark length")
    say s!"greedy n={n}, m={m}: primal tree has {len'} leaves"
    let stop ← IO.monoMsNow
    unless len==m && len'==m && reprStr a==reprStr b do throw (IO.userError "benchmark tree")
    say s!"greedy n={n} m={m}: dual={mid-start} ms, cached primal={stop-mid} ms; identical tree"
  for seed in List.range 12 do
    let n := 4+seed%5
    let f := coordinateForms (seed+830) n (3+seed%7)
    let a := fastGreedyTree n f
    let b := coordinateGreedyTree n f
    unless reprStr a==reprStr b do throw (IO.userError "coordinate greedy tree")
    unless treeCount n b==Int.ofNat ((words n).filter (testForms f)).length do
      throw (IO.userError "coordinate greedy count")
  say "12 ordinary coordinate greedy trees identical, all counts match exhaustive evaluation"
  for (n,m) in [(16,12),(24,14)] do
    let f := coordinateForms 971 n m
    let start ← IO.monoMsNow
    let a := fastGreedyTree n f
    say s!"ordinary n={n} m={m}: dual tree has {a.flatten.length} leaves"
    let mid ← IO.monoMsNow
    let b := coordinateGreedyTree n f
    say s!"ordinary n={n} m={m}: occurrence tree has {b.flatten.length} leaves"
    let stop ← IO.monoMsNow
    unless reprStr a==reprStr b do throw (IO.userError "ordinary benchmark")
    say s!"coordinate greedy n={n} m={m}: dual={mid-start} ms, occurrence={stop-mid} ms; identical tree"
  for n in [4,8,12,16] do
    let f := allEdges (unitSeeds n)
    for t in [balancedTree f,forestTree (f.map ClauseTree.leaf)] do
      let mut peak := 0
      let mut witness := 0
      let mut found := false
      for (a,b) in treeCuts [] t do
        let rank := (sharedFlags (flags n a) (flags n b)).count true
        peak := max peak rank
        if !found && n^2/3≤a.length && n^2/3≤b.length then
          unless rank^2≥n^2/3 && rank==primalCutRank n [] a b do
            throw (IO.userError "balanced rank")
          witness := rank
          found := true
      unless found do throw (IO.userError "missing balanced cut")
      say s!"dense n={n} m={f.length}: peak rank={peak}, balanced witness rank={witness}; exact solution count is one by theorem"
      if n==4 then
        unless treeCount n t==1 do throw (IO.userError "dense count")
