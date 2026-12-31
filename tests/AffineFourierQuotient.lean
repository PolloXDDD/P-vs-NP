import PvsNP.AffineFourierIndependentProfile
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
    for _ in List.range ((seed+j)%5) do
      let mut ms := []
      for _ in List.range n do
        state := (1664525*state+1013904223)%4294967296
        ms := ((state/65536)%2==1)::ms
      state := (1664525*state+1013904223)%4294967296
      c := ((ms,(state/256)%2==1),(state/65536)%2==1)::c
    f := c::f
  return f

def sharedMask (n k i : Nat) : Bits :=
  (List.range n).map fun j => j==i || j≥k

def sharedLiteral (n k i : Nat) (v : Bool) : FormLiteral :=
  ((sharedMask n k i,false),v)

def independentPairs (n k : Nat) : FormCNF :=
  (List.range (k/2)).map fun j =>
    [sharedLiteral n k (2*j) true,sharedLiteral n k (2*j+1) true]

def check (n : Nat) (rs : System) (f : FormCNF) (want : Nat) (z : Solved) : IO Unit := do
  unless z.count==want do throw (IO.userError s!"count {z.count} != {want}")
  match z.witness with
  | none => unless want==0 do throw (IO.userError "missing witness")
  | some w =>
    unless want>0 && w.length==n && systemTest rs w && testForms f w do
      throw (IO.userError "invalid witness")

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut pointChecks := 0
  let mut independent := 0
  let mut merged := 0
  for seed in List.range 120 do
    let n := 2+seed%6
    let f0 := randomForms (seed+1987) n (1+seed%7)
    let f := if seed%4==0 then f0 else f0.filter (fun c => !c.isEmpty)
    let rs : System := if seed%3==0 then [((unitSeeds n)[0]!,seed%2==0)] else []
    let want := ((words n).filter (testForms f)).length
    let wantR := ((words n).filter fun a => systemTest rs a && testForms f a).length
    if want>0 then sat := sat+1 else unsat := unsat+1
    let some p := buildPlan n (homogeneous f) | throw (IO.userError "homogeneous plan")
    unless pivotCount p+p.freeCount==n do throw (IO.userError "dimension")
    let q := quotientFormula p f
    let qCount := ((words (pivotCount p)).filter (testForms q)).length
    unless want==2^p.freeCount*qCount do throw (IO.userError "quotient multiplicity")
    for a in words n do
      let w := quotientSeed p a
      let v := freeSeed p a
      unless decodePair p w v==a && testForms q w==testForms f a do
        throw (IO.userError "cube inverse or test")
      pointChecks := pointChecks+1
    let z := quotientSolve true n f
    check n [] f want z
    check n rs f wantR (quotientRestrictedSolve false n rs f)
    let t := balancedTree f
    check n [] f want (orderedIndependentSolve false n f)
    if seed<12 then check n [] f want (greedyIndependentSolve true n f)
    unless (independentRanks n t).sum==observableRank n f do throw (IO.userError "rank sum")
    for i in List.range (f.length+1) do
      let a := f.take i
      let b := f.drop i
      if primalCutRank n [] a b==0 then
        let ca := ((words n).filter (testForms a)).length
        let cb := ((words n).filter (testForms b)).length
        unless 2^n*want==ca*cb do throw (IO.userError "independent count")
        independent := independent+1
        if ca>0 && cb>0 then
          let u := ((words n).filter (testForms a)).head!
          let v := ((words n).filter (testForms b)).head!
          let some w := mergeWitness n a b u v | throw (IO.userError "witness merger")
          unless testForms f w do throw (IO.userError "merged witness")
          merged := merged+1
    if seed%30==29 then say s!"random {seed+1}/120"
  say s!"random 120: SAT={sat}, UNSAT={unsat}, {pointChecks} cube inverse checks, 372 solver checks, independent cuts={independent}, merged witnesses={merged}"
  for n in [64,128,256] do
    let k := 4
    let f : FormCNF := [[sharedLiteral n k 0 true,sharedLiteral n k 1 true],
      [sharedLiteral n k 0 false,sharedLiteral n k 2 true],
      [sharedLiteral n k 3 true,sharedLiteral n k 1 false]]
    let some p := buildPlan n (homogeneous f) | throw (IO.userError "low rank plan")
    unless pivotCount p==4 do throw (IO.userError "unexpected rank")
    let c := ((words 4).filter (testForms (quotientFormula p f))).length
    let z := quotientSolve true n f
    check n [] f (2^(n-4)*c) z
    say s!"dense overlapping masks n={n}: rank=4, kernel={p.freeCount}, quotient count={c}, exact count={z.count}"
  for (n,k) in [(32,16),(64,32),(128,64)] do
    let f := independentPairs n k
    let t := balancedTree f
    let ranks := independentRanks n t
    unless ranks.length==k/2 && ranks.all (·==2) do throw (IO.userError "independent pairs rank profile")
    let start ← IO.monoMsNow
    let z := independentTreeSolve true n t
    check n [] f (3^(k/2)*2^(n-k)) z
    say s!"shared-tail independent pairs n={n}, clauses={f.length}, rank={k}, split leaves={ranks.length}, maximum leaf rank={ranks.foldl max 0}, exact count={z.count}"
    let stop ← IO.monoMsNow
    say s!"independent solve elapsed (local, not bound): {stop-start}ms"
  let l := sharedLiteral 64 2 0 true
  let g : FormCNF := [[l],[((l.1.1,false),false)]]
  check 64 [] g 0 (independentTreeSolve true 64 (balancedTree g))
  say "nonzero cut with opposed units: exact UNSAT via fallback"
