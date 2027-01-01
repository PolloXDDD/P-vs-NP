import PvsNP.BooleanClosureCost
import PvsNP.BooleanDegreeLimits

open PvsNP PvsNP.CNF BooleanPolynomial BooleanPolynomial.Calculus
open BooleanPolynomial.Calculus.Closure
open ParityProjection (words)

def row (w seed : Nat) : Bits := (List.range w).map fun i => (seed / 2^i)%2==1

def matrix (m r seed : Nat) : List Bits :=
  (List.range r).map fun i => row m ((seed*1103515245+i*12345+seed*i*31)/256)

def matrixTests : IO Unit := do
  for seed in List.range 240 do
    let m := seed%4
    let k := seed%5
    let r := seed%6
    let high := matrix m r seed
    let low := matrix k r (seed+3)
    let out := image m k high low
    let brute := ((words r).filter fun w => sum m w high==List.replicate m false).map (fun w => sum k w low)
    let images := (words out.length).map fun w => sum k w out
    unless out.length≤r && brute.all images.contains && images.all brute.contains do
      throw (IO.userError s!"kernel/image mismatch {seed}")
    for w in words k do
      unless member k out w == images.contains w do throw (IO.userError "membership mismatch")
  IO.println "240 overflow/low matrix pairs: exact image and span membership versus exhaustive coefficient cubes."

def randomPoly (n d seed : Nat) : Poly :=
  ((Degree.basis n d).zipIdx.filter fun t => ((seed*1103515245+t.2*12345+seed*t.2*31)/256)%2==1).map fun t => (t.1,1)

def operatorTests : IO Unit := do
  for seed in List.range 120 do
    let n := seed%4+1
    let d := seed%n
    let ps := (List.range (seed%5)).map fun i => randomPoly n d (seed+i*13)
    let l : Literal := ⟨seed%n,seed%2==0⟩
    let out := consequences n d ps l
    let brute := ((words ps.length).map fun w => product n (combo w ps) l).filter (degreeOK n d)
    let bvec := brute.map (Degree.coefficients (Degree.basis n d))
    let ovec := (words out.length).map fun w => Degree.coefficients (Degree.basis n d) (combo w out)
    unless out.all (degreeOK n d) && bvec.all ovec.contains && ovec.all bvec.contains do
      throw (IO.userError s!"polynomial operator mismatch {seed}")
  IO.println "120 literal-multiplier spaces: computed image equals full legal-combination image."
  let x := varPoly 2 0
  let y := varPoly 2 1
  let ps := [reduce (x++y),reduce (x++y++constant 2 1)]
  let l : Literal := ⟨1,false⟩
  let out := consequences 2 1 ps l
  unless ps.all (fun p => !(degreeOK 2 1 (product 2 p l))) &&
    !member (Degree.basis 2 1).length (vectors 2 1 ps) (Degree.coefficients (Degree.basis 2 1) y) &&
    member (Degree.basis 2 1).length (vectors 2 1 out) (Degree.coefficients (Degree.basis 2 1) y) do
    throw (IO.userError "mixed-cancellation example")
  IO.println "Mixed cancellation: neither (x+y)y nor (x+y+1)y has degree one; their sum y is a new legal row."

def step (s : Nat) : Nat := (1664525*s+1013904223)%4294967296

def randomCNF (n seed : Nat) : Formula := Id.run do
  let mut s := seed+1
  let mut f : Formula := []
  for _ in List.range (seed%7) do
    s := step s
    let k := (s/65536)%4
    let mut c : Clause := []
    for _ in List.range k do
      s := step s
      c := ⟨(s/65536)%n,(s/4096)%2==1⟩::c
    f := c::f
  return f

def main (args : List String) : IO Unit := do
  matrixTests
  operatorTests
  let mut sat := 0
  let mut unsat := 0
  for seed in List.range 100 do
    let n := seed%3+1
    let f := randomCNF n seed
    let truth := (words n).any fun a => formulaSat a f
    let result := detect n n f
    unless result== !truth do throw (IO.userError s!"full degree mismatch {seed}")
    let rs := finalBasis n n f
    unless rs.length≤(Degree.basis n n).length && round n n rs==rs do
      throw (IO.userError "fixed point")
    if truth then sat := sat+1 else unsat := unsat+1
  IO.println s!"100 arbitrary small CNFs: {sat} SAT, {unsat} UNSAT; exact full-degree answers and fixed points."
  for k in (if args.contains "--slow" then [1,2,3,4] else [1,2,3]) do
    let n := 2*k+1
    let f := chain k
    let start ← IO.monoMsNow
    let result := detect n 3 f
    unless result do throw (IO.userError s!"chain {n}")
    IO.println s!"Automatically found degree-three contradiction for chain {n} variables in {(← IO.monoMsNow)-start} ms"
    (← IO.getStdout).flush
  if args.contains "--slow" then
    unless !(Degree.generate 9 3 (chain 4)).isSome do throw (IO.userError "static comparison")
    IO.println "Dynamic closure finds a contradiction missed by the static degree-three system."
