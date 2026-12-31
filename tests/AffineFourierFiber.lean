import PvsNP.AffineFourierFiberBudget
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

def mask (n i : Nat) : Bits := (List.range n).map (·==i)
def rotatedMask (n i : Nat) : Bits :=
  (List.range n).map fun j => j==i || (i>0 && j==i-1)
def literal (n i : Nat) (rot sign : Bool) : FormLiteral :=
  ((if rot then rotatedMask n i else mask n i,false),sign)

def hub (n : Nat) (rot : Bool) : FormCNF :=
  (List.range (n-1)).map fun j => [literal n 0 rot true,literal n (j+1) rot true]

def twoHubs (n : Nat) (rot : Bool) : FormCNF :=
  (List.range (n-2)).map fun j => [literal n (j%2) rot true,literal n (j+2) rot true]

def check (n : Nat) (f g : FormCNF) (want : Nat) (z : Solved) : IO Unit := do
  unless z.count==want do throw (IO.userError s!"count {z.count} != {want}")
  match z.witness with
  | none => unless want==0 do throw (IO.userError "missing witness")
  | some w =>
    unless want>0 && w.length==n && testForms (f++g) w do throw (IO.userError "invalid witness")

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut fiberChecks := 0
  let mut pointChecks := 0
  let mut ranks : List Nat := []
  let mut visits := 0
  let mut fullVisits := 0
  for seed in List.range 120 do
    let n := 2+seed%6
    let f0 := randomForms (seed+2861) n (1+seed%8)
    let f := if seed%4==0 then f0 else f0.filter (fun c => !c.isEmpty)
    let cut := seed%(f.length+1)
    let a := f.take cut
    let b := f.drop cut
    let want := ((words n).filter (testForms f)).length
    if want>0 then sat := sat+1 else unsat := unsat+1
    let some p := fiberPlan n a b | throw (IO.userError "missing fiber plan")
    let r := cutRank n [] a b
    ranks := r::ranks
    unless pivotCount p==r && p.freeCount+r==n && fiberBranches n a b==2^r do
      throw (IO.userError "fiber dimension")
    for w in words r do
      let fa := fiberFormula p w a
      let fb := fiberFormula p w b
      unless cutRank p.freeCount [] fa fb==0 do throw (IO.userError "fiber not independent")
      unless observableRank p.freeCount fa+r==observableRank n a &&
        observableRank p.freeCount fb+r==observableRank n b do throw (IO.userError "conditional rank budget")
      let ca := ((words p.freeCount).filter (testForms fa)).length
      let cb := ((words p.freeCount).filter (testForms fb)).length
      let wantF := ((words n).filter fun v => quotientSeed p v==w && testForms f v).length
      let result := fiberResult true p w a b
      unless 2^p.freeCount*wantF==ca*cb && result.count==wantF do
        throw (IO.userError "fiber product")
      if let some v := result.witness then
        unless quotientSeed p v==w && testForms f v do throw (IO.userError "wrong fiber witness")
      for v in words p.freeCount do
        unless testForms fa v==testForms a (decodePair p w v) &&
          testForms fb v==testForms b (decodePair p w v) do throw (IO.userError "fiber predicate")
        pointChecks := pointChecks+1
      fiberChecks := fiberChecks+1
    unless enumConditionalCount n a b==want && enumConditionalQueries n a b==
      2^observableRank n a+2^observableRank n b do throw (IO.userError "enumerated conditional solver")
    let z := conditionalSolve true n a b
    check n a b want z
    let q := conditionalWitness true n a b
    unless q==z.witness do throw (IO.userError "early witness divergence")
    visits := visits+witnessScans true p a b (words r)
    fullVisits := fullVisits+2^r
    if seed%30==29 then say s!"random {seed+1}/120"
  say s!"120 random: SAT={sat}, UNSAT={unsat}, fiber checks={fiberChecks}, seed checks={pointChecks}, max rank={ranks.foldl max 0}, witness scans={visits}/{fullVisits}"
  for rot in [false,true] do
    let n := 128
    let f := hub n rot
    let a := f.take 63
    let b := f.drop 63
    let some p := fiberPlan n a b | throw (IO.userError "hub fiber plan")
    unless pivotCount p==1 do throw (IO.userError "hub rank")
    let z := conditionalSolve false n a b
    check n a b (2^127+1) z
    let counts := (words 1).map fun w => (fiberResult false p w a b).count
    unless counts.contains 1 && counts.contains (2^127) do throw (IO.userError "hub fiber counts")
    say s!"hub n={n}, rotated={rot}, m={f.length}, common rank=1, fiber counts={counts}, sum={z.count}"
  for rot in [false,true] do
    let n := 18
    let f := twoHubs n rot
    let a := f.take 8
    let b := f.drop 8
    let some p := fiberPlan n a b | throw (IO.userError "two hubs plan")
    unless pivotCount p==2 do throw (IO.userError "two hubs rank")
    let z := conditionalSolve false n a b
    check n a b ((2^8+1)^2) z
    let counts := (words 2).map fun w => (fiberResult false p w a b).count
    unless enumConditionalCount n a b==z.count do throw (IO.userError "two hubs enumeration")
    say s!"two hubs n={n}, rotated={rot}, common rank=2, fiber counts={counts}, sum={z.count}, quotient predicate queries={enumConditionalQueries n a b}"
  let n := 12
  let a : FormCNF := [[literal n 0 true true,literal n 1 true false,literal n 2 true true]]
  let b : FormCNF := [[literal n 0 true false,literal n 1 true true,literal n 2 true false]]
  let some p := fiberPlan n a b | throw (IO.userError "rank three plan")
  unless pivotCount p==3 do throw (IO.userError "rank three")
  let z := conditionalSolve true n a b
  check n a b (6*2^9) z
  unless enumConditionalCount n a b==z.count && enumConditionalQueries n a b==16 do
    throw (IO.userError "rank three charge")
  say s!"rank-three opposing clauses: 8 interface fibers, 16 quotient predicate queries, exact count={z.count}"
