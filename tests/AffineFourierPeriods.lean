import PvsNP.AffineFourierPeriodBarrier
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

def path (n : Nat) (rot : Bool) : FormCNF :=
  (List.range (n-1)).map fun j => [literal n j rot true,literal n (j+1) rot true]
def hub (n : Nat) (rot : Bool) : FormCNF :=
  (List.range (n-1)).map fun j => [literal n 0 rot true,literal n (j+1) rot true]
def grid (side : Nat) (rot : Bool) : FormCNF :=
  let n := side*side
  (List.range n).flatMap fun i =>
    (if i%side+1<side then [[literal n i rot true,literal n (i+1) rot true]] else [])++
    (if i+side<n then [[literal n i rot true,literal n (i+side) rot true]] else [])

def fib (n : Nat) : Nat := ((List.range n).foldl (fun (a,b) _ => (b,a+b)) (0,1)).1

def check (n : Nat) (f : FormCNF) (want : Nat) (z : Solved) : IO Unit := do
  unless z.count==want do throw (IO.userError s!"count {z.count} != {want}")
  match z.witness with
  | none => unless want==0 do throw (IO.userError "missing witness")
  | some w =>
    unless want>0 && w.length==n && testForms f w do throw (IO.userError "invalid witness")


def hidden (n : Nat) : FormCNF :=
  (List.range (n-1)).flatMap fun j =>
    [[literal n 0 false true,literal n (j+1) false true],
     [literal n 0 false true,literal n (j+1) false false]]

def main : IO Unit := do
  let mut checks := 0
  let mut rankDrops := 0
  let mut capHits := 0
  for seed in List.range 100 do
    let n := 2+seed%5
    let f0 := randomForms (seed+5903) n (1+seed%7)
    let f := if seed%4==0 then f0 else f0.filter (fun c => !c.isEmpty)
    let ws := words n
    let want := (ws.filter (testForms f)).length
    let gated := gateFormula f
    unless systemTest (semanticRows (n+1) gated) (gateFlip n)==(want==0) do
      throw (IO.userError "gated period reduction")
    unless (semanticRank (n+1) gated==0)==(want==0) do
      throw (IO.userError "gated rank zero reduction")
    let r := semanticRank n f
    let sr := observableRank n f
    if r<sr then rankDrops := rankDrops+1
    unless r≤sr do throw (IO.userError "rank increased")
    let rows := semanticRows n f
    unless (want%2!=1 || r==n) && ((want==0 || want==2^n)==(r==0)) do
      throw (IO.userError "rank characterization mismatch")
    for k in ws do
      let period := ws.all fun a => testForms f (addBits a k)==testForms f a
      unless period==systemTest rows k do throw (IO.userError "period mismatch")
      checks := checks+1
    for cap in [0,64,4096] do
      if (cappedProduct cap n f).isSome then capHits := capHits+1
      check n f want (cappedSemanticSolve cap true n f)
    check n f want (semanticQuotientSolve true n f)
  say s!"100 random formulas, {checks} exhaustive period checks, 100 gate reductions, {rankDrops} strict rank reductions, {capHits}/300 guarded successes"
  for n in [8,32,64,128] do
    let f := hidden n
    let sr := observableRank n f
    let r := semanticRank n f
    unless sr==n && r==1 do throw (IO.userError "hidden rank mismatch")
    unless (cappedProduct 32 n f).isSome do throw (IO.userError "cap should suffice")
    let z := cappedSemanticSolve 32 true n f
    check n f (2^(n-1)) z
    say s!"hidden: vars={n}, clauses={f.length}, syntactic rank={sr}, semantic rank={r}, count={z.count}, cap=32"
  let wide := [(List.range 100).map fun i => literal 100 i false true]
  unless (cappedProduct 1024 100 wide).isNone do throw (IO.userError "wide clause cap did not abort")
  say "wide 100-literal clause rejected by guard before expansion"
