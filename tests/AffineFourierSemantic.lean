import PvsNP.AffineFourierRelativeEvent
open PvsNP PvsNP.CNF ParityProjection Affine Fourier

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def mask (n i : Nat) : Bits := (List.range n).map (·==i)
def literal (n i : Nat) (positive : Bool) : FormLiteral := ((mask n i,false),positive)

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

def check (n : Nat) (rs : System) (f : FormCNF) (want : Nat) (triple : Bool) : IO Solved := do
  let z := semanticSolve triple n rs f
  unless z.count==want do throw (IO.userError s!"count {z.count} != {want}")
  match z.witness with
  | none => unless want==0 do throw (IO.userError "missing witness")
  | some w =>
    unless want>0 && w.length==n && systemTest rs w && testForms f w do
      throw (IO.userError "bad original-coordinate witness")
  return z

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut queryTotal := 0
  let mut pointChecks := 0
  let mut relativeChecks := 0
  let mut relativeClauses := 0
  for seed in List.range 120 do
    let n := 2+seed%6
    -- Include both empty clauses and mostly non-empty cases.
    let f0 := randomForms (seed+817) n (1+seed%7)
    let f := if seed%4==0 then f0 else f0.filter (fun c => !c.isEmpty)
    let rs : System := if seed%3==0 then [(mask n 0,seed%2==0)] else []
    let want := ((words n).filter fun a => systemTest rs a && testForms f a).length
    if want>0 then sat := sat+1 else unsat := unsat+1
    let reduced := reducedFormula n f
    unless reduced.length≤f.length && degree reduced≤degree f do
      throw (IO.userError "normalization growth")
    for a in words n do
      unless testForms reduced a==testForms f a do throw (IO.userError "pointwise reduction")
      pointChecks := pointChecks+1
    for t in [false,true] do
      let _ ← check n rs f want t
    if let some p := Union.prepare n rs f then
      let g := relativeFormula p
      let g' := (rebaseProblem p).formula
      unless g.all (fun c => c.length≥2) do throw (IO.userError "relative unit remained")
      for a in words p.1.key.free do
        unless testForms g a==testForms g' a do throw (IO.userError "relative rebase")
        relativeChecks := relativeChecks+1
      relativeClauses := relativeClauses+g.length
    let w := findSeed n f
    unless w.isSome==((words n).any (testForms f)) do throw (IO.userError "seed query decision")
    if let some a := w then
      unless a.length==n && testForms f a && chooseFast n f==chooseSeed n f do
        throw (IO.userError "seed selection")
      queryTotal := queryTotal+fastQueries n f
    if seed%30==29 then say s!"random {seed+1}/120"
  say s!"random 120: SAT={sat}, UNSAT={unsat}, 240 semantic solver checks, {pointChecks} pointwise comparisons, seed path queries={queryTotal}"
  say s!"relative rebase: {relativeChecks} pointwise checks, {relativeClauses} retained clauses, no relative unit"
  for n in [4,8,16,32,64] do
    let f := allEdges (unitSeeds n)
    let start ← IO.monoMsNow
    let some r := unitRebase n [] f | throw (IO.userError "dense unit base")
    unless r.base.key.free==0 && r.formula.isEmpty do throw (IO.userError "dense not reduced")
    let z ← check n [] f 1 true
    unless z.witness==some (List.replicate n false) do throw (IO.userError "dense witness")
    say s!"dense n={n}, m={f.length}, literal degree {degree f}->0, dimension {n}->0, count={z.count}"
    let stop ← IO.monoMsNow
    say s!"dense rebase plus full solve (including repeated preprocessing): {stop-start} ms"
  let n := 128
  let rs : System := (List.range 124).map fun j =>
    (addBits (mask n (j+1)) (mask n 0),j%2==1)
  let f : FormCNF := [[literal n 0 true,literal n 125 true],
    [literal n 0 false,literal n 126 true]]
  let some r := unitRebase n rs f | throw (IO.userError "large affine base")
  unless r.base.key.free==4 do throw (IO.userError "large affine dimensions")
  let z ← check n rs f 8 true
  let some p := prepareRebased true r.base.key.free [] r.formula | throw (IO.userError "prepared")
  say s!"128 original variables with 124 affine restrictions: first free={r.base.key.free}, second free={p.base.key.free}, residual clauses={p.formula.length}, count={z.count}, witness queries={fastQueries p.base.key.free p.formula}"
  -- A family with repeated forced literals, a tautology, and an empty clause.
  let u := literal 4 0 true
  let v := literal 4 0 false
  let f : FormCNF := [[u,u],[u,v],[],[literal 4 1 true]]
  let _ ← check 4 [] f 0 true
  say "explicit repeated unit + tautology + empty clause: UNSAT"
