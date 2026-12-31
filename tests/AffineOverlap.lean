import PvsNP.AffinePairWitness
import PvsNP.AffineInferenceExample

open PvsNP PvsNP.CNF ParityProjection Affine
abbrev UProblem := Union.Problem

def mask (n i : Nat) : Bits := (List.range n).map (· == i)
def var (n i : Nat) (b : Bool) : FormLiteral := ((mask n i,false),b)
def xorVar (n i j : Nat) (b : Bool) : FormLiteral :=
  (((List.range n).map fun k => k==i || k==j,false),b)

def randomForms (seed n m : Nat) : FormCNF := Id.run do
  let mut state := seed
  let mut f := []
  for j in List.range m do
    let mut c := []
    for _ in List.range (1+(seed+j)%4) do
      let mut mask := []
      for _ in List.range n do
        state := (1664525*state+1013904223)%4294967296
        mask := ((state/65536)%2==1)::mask
      state := (1664525*state+1013904223)%4294967296
      c := ((mask,false),(state/65536)%2==1)::c
    f := c::f
  return f


def bitWord (n v : Nat) : Bits := (List.range n).map fun i => v.testBit i

def planeClause (n : Nat) (vs : List Nat) : List FormLiteral :=
  ((List.range (2^n)).filterMap fun k =>
    if k==0 then none else
    let cs := bitWord n k
    let b := dot cs (bitWord n vs.head!)
    if vs.all (fun v => dot cs (bitWord n v)==b) then some ((cs,false),!b)
    else none)

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def stats (n : Nat) (f : FormCNF) : IO Unit := do
  let some p := Union.prepare n [] f | throw (IO.userError "unexpected base contradiction")
  say s!"free={p.1.key.free}, events={p.2.length}, base={2^p.1.key.free}, mass={Union.mass p.2}, tree={Union.treeBound n p.2}, noTriple={Union.noTriples n p.2}, exactPair={Union.certifiedPairCount n p}"

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut density := 0
  let mut pair := 0
  let mut tree := 0
  let mut improved := 0
  let mut four := 0
  let mut nonzeroCost := 0
  let mut charged := 0
  for seed in List.range 160 do
    let n := 2+seed%5
    let f := randomForms (seed+91) n (1+seed%12)
    let rs : System := if seed%5==0 then [(mask n 0,seed%2==0)] else []
    let expected := ((words n).filter fun a => systemTest rs a && testForms f a).length
    let good := Union.overlapDecision n rs f
    unless good==(expected>0) do throw (IO.userError s!"overlap decision error {seed}")
    if f.length≤4 then
      unless Union.fourDecision n rs f==good do throw (IO.userError "four decision mismatch")
      four := four+1
    if good then sat := sat+1 else unsat := unsat+1
    if let some p := Union.prepare n rs f then
      let b := Union.treeBound n p.2
      let m := Union.mass p.2
      let exactHit := ((words n).filter (Union.hit p.2)).length
      unless exactHit≤b && b≤m do throw (IO.userError "union bound mismatch")
      let mult := (words n).all fun a => Union.multiplicity p.2 a≤2
      unless Union.noTriples n p.2==mult do throw (IO.userError "triple certificate mismatch")
      if let some k := Union.certifiedPairCount n p then
        unless k==expected do throw (IO.userError "pair count mismatch")
        pair := pair+1
      if good && (Union.overlapEarly n p || Union.noTriples n p.2) then
        let some a := Union.coverageWitness n rs f | throw (IO.userError "missing charged witness")
        unless a.length==n && systemTest rs a && testForms f a do throw (IO.userError "invalid charged witness")
        charged := charged+1
      if Union.overlapEarly n p then
        let c := Union.chargedCost n p.1.key.free (Union.treeCharged n p)
        unless c≤2*p.1.key.free*(2*p.2.length+1) do throw (IO.userError "charged cost mismatch")
        tree := tree+1
        unless good do throw (IO.userError "invalid tree certificate")
        if !Union.early p then improved := improved+1
      if Union.early p then
        density := density+1
        let some a := Union.densityWitness n p.1.key.free p | throw (IO.userError "missing density witness")
        unless a.length==n && systemTest rs a && testForms f a do throw (IO.userError "invalid witness")
        let cost := Union.densityCost n p.1.key.free p
        unless cost≤2*n*(f.length+1) do throw (IO.userError "cost mismatch")
        if cost>0 then nonzeroCost := nonzeroCost+1
  say s!"random 160: SAT={sat}, UNSAT={unsat}, four={four}, density={density}, tree={tree}, improved={improved}, pair={pair}, witnesses with nonzero split cost={nonzeroCost}, charged witnesses={charged}"
  say "four disjoint nonparallel lines:"
  stats 3 Union.fourLines
  unless !Union.fourDecision 3 [] Union.fourLines && !Union.overlapDecision 3 [] Union.fourLines do
    throw (IO.userError "four-line partition not rejected")
  let n := 32
  let f := (List.range 4).map fun i => [var n 0 true,var n (i+1) true]
  say "four mutually overlapping codim-two events:"
  stats n f
  let some p := Union.prepare n [] f | throw (IO.userError "no base")
  unless !Union.early p && Union.overlapEarly n p && Union.fourDecision n [] f do
    throw (IO.userError "overlap improvement failed")
  let some tw := Union.treeWitness n p | throw (IO.userError "overlap witness failed")
  unless tw.length==n && testForms f tw do throw (IO.userError "tree witness invalid")
  say s!"tree-only witness: charge={Union.chargedCost n p.1.key.free (Union.treeCharged n p)}"
  let planes := [[4,7,9,10],[0,1,10,11],[4,6,13,15],[1,6,11,12],[2,3,12,13],[0,7,9,14]]
  let g := planes.map (planeClause 4)
  say "six affine planes, bounded multiplicity two:"
  stats 4 g
  let some p := Union.prepare 4 [] g | throw (IO.userError "no base")
  unless Union.certifiedPairCount 4 p==some 2 && Union.overlapDecision 4 [] g do
    throw (IO.userError "pair certificate failed")
  let some pw := Union.pairWitness 4 p | throw (IO.userError "pair witness failed")
  unless pw.length==4 && testForms g pw do throw (IO.userError "pair witness invalid")
  say s!"pair-only witness: charge={Union.chargedCost 4 p.1.key.free (Union.pairCharged 4 p)}"
  let wide := 64
  let some wp := Union.prepare wide [] g | throw (IO.userError "wide pair base missing")
  unless Union.certifiedPairCount wide wp==some (2^61) do throw (IO.userError "wide pair count mismatch")
  let some wa := Union.pairWitness wide wp | throw (IO.userError "wide pair witness missing")
  unless wa.length==wide && testForms g wa do throw (IO.userError "wide pair witness invalid")
  say s!"six planes extended to 64 variables: exact 2^61, witness charge={Union.chargedCost wide wp.1.key.free (Union.pairCharged wide wp)}"
  for n in [16,32,64] do
    let sparse := [[var n 0 true,var n 1 true],[var n (n/2) true,var n (n/2+1) true],
      [var n (n-2) true,var n (n-1) true]]
    let some p := Union.prepare n [] sparse | throw (IO.userError "no base")
    let some a := Union.densityWitness n p.1.key.free p | throw (IO.userError "no wide witness")
    let cost := Union.densityCost n p.1.key.free p
    unless a.length==n && testForms sparse a && cost≤2*n*4 do throw (IO.userError "invalid wide witness")
    say s!"wide n={n}: density witness valid, intersections charge={cost}, bound={2*n*4}"
  say "All overlap and witness tests passed."
