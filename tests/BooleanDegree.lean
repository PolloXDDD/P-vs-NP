import PvsNP.BooleanDegreeLimits

open PvsNP PvsNP.CNF BooleanPolynomial Degree
open ParityProjection (words value)

def clauseWords : Nat → List Clause
  | 0 => [[]]
  | n+1 =>
    let cs := clauseWords n
    cs ++ cs.map (fun c => ⟨n,false⟩::c) ++ cs.map (fun c => ⟨n,true⟩::c)

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let ss := subsets xs; ss ++ ss.map (x::·)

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

def checkFormula (n : Nat) (f : Formula) : IO Bool := do
  let truth := (words n).any fun a => formulaSat a f
  unless fullSat n f==truth && adaptiveSAT f==truth do
    throw (IO.userError s!"incorrect algebraic decision {n} with {f.length} clauses")
  let mut seen := false
  for d in List.range (n+1) do
    match generate n d f with
    | none =>
      if seen then throw (IO.userError "nonmonotone degree")
    | some m =>
      unless !truth && verify n d f m &&
        m.length≤1+f.length*(n+1)^d do
        throw (IO.userError "invalid proof")
      seen := true
  unless seen== !truth do throw (IO.userError "missing full proof")
  return truth

def chain (k : Nat) : Formula :=
  [[⟨0,false⟩,⟨1,true⟩],[⟨k,false⟩,⟨0,false⟩],
   [⟨0,true⟩,⟨k+1,true⟩],[⟨2*k,false⟩,⟨0,true⟩]] ++
  (List.range (k-1)).map (fun i => [⟨i+1,false⟩,⟨i+2,true⟩]) ++
  (List.range (k-1)).map (fun i => [⟨k+i+1,false⟩,⟨k+i+2,true⟩])

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  for n in [0,1,2] do
    for f in subsets (clauseWords n) do
      if ← checkFormula n f then sat := sat+1 else unsat := unsat+1
  for seed in List.range 140 do
    if ← checkFormula (seed%5+1) (randomCNF (seed%5+1) seed) then
      sat := sat+1 else unsat := unsat+1
  IO.println s!"{sat+unsat} exact CNFs: {sat} SAT, {unsat} UNSAT; checked all degrees and monotonicity."
  for seed in List.range 60 do
    let n := seed%3+1
    let f := randomCNF n seed
    let truth := (words n).any fun a => formulaSat a f
    match solveCNF f with
    | none => unless !truth do throw (IO.userError "witness missing")
    | some w => unless truth && PvsNP.CNF.check w f do throw (IO.userError "witness invalid")
  IO.println "60 original-CNF witnesses/decisions verified."
  for d in List.range 6 do
    let m := generate 5 d chainConflict
    unless m.isSome==(d≥3) do throw (IO.userError "degree separation")
    IO.println s!"5-variable chain: degree {d}, {(basis 5 d).length} coordinates, {(system 5 d chainConflict).length} rows, refutation={m.isSome}"
  for k in [2,3,4] do
    let n := 2*k+1
    let f := chain k
    let start ← IO.monoMsNow
    let some (d,m) := firstRefutation n f 4 | throw (IO.userError "extended chain")
    unless verify n d f m && d==(if n≤7 then 3 else 4) do throw (IO.userError "extended chain proof")
    IO.println s!"chain {n} variables: first degree {d}, {(basis n d).length} monomials, {m.length} proof bits, {(m.filter id).length} selected, {(← IO.monoMsNow)-start} ms"
    (← IO.getStdout).flush
  for n in [0,1,2,3,4,5] do
    let f := Refutation.wideConflict n
    let some (d,m) := firstRefutation n f n | throw (IO.userError "wide")
    unless d==n && verify n d f m do throw (IO.userError "wide threshold")
  IO.println "Wide conflict: first successful degree is n for all tested n=0..5."
  let repeated : Clause := List.replicate 1000 ⟨0,true⟩
  unless (clauseFalse 128 repeated).length==2 do throw (IO.userError "duplicate clause")
  IO.println s!"128-variable degree-two basis: {(basis 128 2).length} monomials, duplicate clause 1000 literals: 2 normalized terms."
  unless !(verify 5 3 chainConflict (true::degreeThreeMask)) &&
    !(verify 5 3 chainConflict (List.replicate 115 false)) &&
    !(verify 4 3 chainConflict degreeThreeMask) do
    throw (IO.userError "malformed proof acceptance")
  IO.println "Malformed width and masks rejected."
