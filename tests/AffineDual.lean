import PvsNP.AffineDualDecision

open PvsNP PvsNP.CNF
open Affine (Row System dot)
open Affine.Dual
open ResolutionWidth.ParityCert
open ParityProjection (words value)

def systems (rows : List Row) : Nat → List System
  | 0 => [[]]
  | k+1 => rows.flatMap fun r => (systems rows k).map (r::·)

def rowsAt (n : Nat) : List Row := (words n).flatMap fun w => [(w,false),(w,true)]

def checkSystem (n : Nat) (rs : System) : IO Bool := do
  let sat := (words n).any fun a => rs.all fun r => dot r.1 a==r.2
  let both := Affine.Dual.solveCertified n rs
  unless both.primal==Affine.solve n rs && both.dual==Affine.Dual.generate n rs do
    throw (IO.userError "combined primal/dual mismatch")
  match both.dual with
  | none =>
    unless sat && (Affine.solve n rs).isSome do
      throw (IO.userError s!"missed inconsistency {n}, {rs}")
  | some mask =>
    unless !sat && Affine.Dual.verify n rs mask && mask.length==rs.length &&
      Affine.contradiction (pick rs mask) do
      throw (IO.userError s!"invalid provenance {n}, {rs}, {mask}")
  return sat

def randomStep (s : Nat) := (1664525*s+1013904223)%4294967296

def randomRows (n seed : Nat) : System := Id.run do
  let mut s := seed+1
  let mut rs : System := []
  for _ in List.range (seed%12) do
    s := randomStep s
    let k := (s/65536)%(n+1)
    let mut w : Bits := []
    for _ in List.range k do
      s := randomStep s
      w := ((s/65536)%2==1)::w
    s := randomStep s
    rs := (w,(s/65536)%2==1)::rs
  return rs

def claimsFrom (n seed : Nat) : List Claim :=
  (randomRows n seed).map fun r =>
    ((List.range (min n 4)).filter (value r.1),r.2)

def randomCNF (n seed : Nat) : Formula := Id.run do
  let mut s := seed+1
  let mut f : Formula := []
  for _ in List.range (seed%9) do
    s := randomStep s
    let k := (s/65536)%4
    let mut c : Clause := []
    for _ in List.range k do
      s := randomStep s
      c := ⟨(s/65536)%n,(s/4096)%2==1⟩::c
    f := c::f
  return f

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  for n in [0,1,2] do
    for k in [0,1,2,3] do
      for rs in systems (rowsAt n) k do
        if ← checkSystem n rs then sat := sat+1 else unsat := unsat+1
  for seed in List.range 240 do
    if ← checkSystem (seed%7) (randomRows (seed%7) seed) then
      sat := sat+1
    else unsat := unsat+1
  IO.println s!"{sat+unsat} matrix systems: {sat} consistent, {unsat} inconsistent, including ragged rows"
  let mut fsat := 0
  let mut funsat := 0
  for seed in List.range 240 do
    let n := seed%6
    let rs := claimsFrom n seed
    let f := formula n rs
    let truth := (words n).any fun a => Affine.test f (value a)
    match decidePartial 4 n f with
    | .sat w => unless truth && w.length==n && Affine.test f (value w) do
        throw (IO.userError "combined SAT")
    | .unsat cs => unless !truth && verifyDerived 4 n f cs do
        throw (IO.userError "combined UNSAT")
    | .unknown => throw (IO.userError "parity formula UNKNOWN")
    match certify n f rs,generateDerived 4 n f with
    | none,none =>
      unless truth do throw (IO.userError "missed parity CNF")
      fsat := fsat+1
    | some explicit,some derived =>
      unless !truth && ResolutionWidth.ParityCert.verify n f explicit &&
          verifyDerived 4 n f derived do
        throw (IO.userError "invalid CNF-derived certificate")
      funsat := funsat+1
    | _,_ => throw (IO.userError "explicit vs automatic")
  IO.println s!"240 canonical parity CNFs: {fsat} SAT, {funsat} UNSAT, both explicit and automatic checks agree"
  let mut yes := 0
  let mut no := 0
  let mut unknown := 0
  for seed in List.range 300 do
    let n := seed%5+1
    let f := randomCNF n seed
    let truth := (words n).any fun a => Affine.test f (value a)
    match decidePartial 4 n f with
    | .sat w =>
      unless truth && w.length==n && Affine.test f (value w) do
        throw (IO.userError "random arbitrary SAT")
      yes := yes+1
    | .unsat cs =>
      unless !truth && verifyDerived 4 n f cs do
        throw (IO.userError "random arbitrary UNSAT")
      no := no+1
    | .unknown => unknown := unknown+1
  IO.println s!"300 arbitrary CNFs: {yes} checked SAT, {no} checked UNSAT, {unknown} UNKNOWN"
  let grid := ResolutionWidth.Square.fastGraph 4
  let reversed := grid.formula.map List.reverse
  let some revproof := generateDerived 4 grid.edges.length reversed | throw (IO.userError "reordered clauses")
  unless verifyDerived 4 grid.edges.length reversed revproof do
    throw (IO.userError "reordered parity certificate")
  IO.println "Automatic checker handles reordered literals in every grid clause."
  let nonlin : Formula :=
    [[⟨0,false⟩,⟨1,true⟩],[⟨1,false⟩,⟨2,true⟩],[⟨2,false⟩,⟨0,false⟩],
     [⟨0,true⟩,⟨3,true⟩],[⟨3,false⟩,⟨4,true⟩],[⟨4,false⟩,⟨0,true⟩]]
  unless !(words 5).any (fun a => Affine.test nonlin (value a)) &&
    (generateDerived 4 5 nonlin).isNone do
    throw (IO.userError "nonlinear UNKNOWN example")
  match decidePartial 4 5 nonlin with
  | .unknown => pure ()
  | _ => throw (IO.userError "nonlinear combined UNKNOWN")
  IO.println "Nonlinear UNSAT example: no contradiction in extracted parity equations (UNKNOWN as intended)."
  for n in [2,4,8,12,16,24,32] do
    let g := ResolutionWidth.Square.fastGraph n
    let rs := fastSquareClaims n
    let f := g.formula
    let start ← IO.monoMsNow
    let some out := certify g.edges.length f rs | throw (IO.userError "grid generation")
    unless ResolutionWidth.ParityCert.verify g.edges.length f out && out.length==n*n do
      throw (IO.userError "grid certificate")
    let elapsed := (← IO.monoMsNow)-start
    IO.println s!"grid {n}x{n}: {g.edges.length} variables, {f.length} clauses, {out.length} selected equations, {elapsed} ms"
    (← IO.getStdout).flush
    if n≤16 then
      let start ← IO.monoMsNow
      let some derived := generateDerived 4 g.edges.length f | throw (IO.userError "automatic grid")
      unless verifyDerived 4 g.edges.length f derived && derived.length==n*n do
        throw (IO.userError "automatic grid proof")
      IO.println s!"  automatic extraction and certification: {derived.length} claims, {(← IO.monoMsNow)-start} ms"
      (← IO.getStdout).flush
  let rs := [([true,false],true),([true,false],false),([false,true],false)]
  let some m := Affine.Dual.generate 2 rs | throw (IO.userError "fixed system")
  unless Affine.Dual.verify 2 rs m && !(Affine.Dual.verify 2 rs (true::m)) &&
    !(Affine.Dual.verify 2 rs (List.replicate rs.length false)) do
    throw (IO.userError "mask mutation")
  IO.println "Malformed and zero masks rejected."
