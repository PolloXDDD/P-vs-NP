import PvsNP.ResolutionTraceBounds

open PvsNP PvsNP.CNF
open PvsNP.CNF.ResolutionProof
open PvsNP.CNF.BooleanPolynomial (formulaSat)
open PvsNP.CNF.BooleanPolynomial.Refutation (wideConflict)

def randomStep (s : Nat) : Nat := (1664525*s+1013904223)%4294967296

def randomFormula (n seed : Nat) : Formula := Id.run do
  let mut s := seed
  let mut f : Formula := []
  for _ in List.range (seed%5) do
    s := randomStep s
    let k := (s/65536)%3
    let mut c : Clause := []
    for _ in List.range k do
      s := randomStep s
      c := ⟨(s/65536)%n,(s/4096)%2==1⟩::c
    f := c::f
  return f

def probe : Machine where
  q := 1
  start := 0
  transition _ a w _ := .halt (a==some true && w==some true)

def main : IO Unit := do
  let mut canonical := 0
  let mut malformed := 0
  for n in List.range 10 do
    for x in ParityProjection.words n do
      let parsed := (Decode.decodeFormula x).isSome
      if parsed then canonical := canonical+1 else malformed := malformed+1
      for w in [[],[true],[false,true]] do
        let want := if parsed then x.head?==some true && w.head?==some true else true
        unless (Trace.combined probe).eval x w (2*n+3)==some want do
          throw (IO.userError "syntax/rewind handoff")
      unless Trace.verifyComplement x [] == !parsed do
        throw (IO.userError "empty trace")
  IO.println s!"{canonical+malformed} input words through length 9, {3*(canonical+malformed)} actual combined machine checks"
  (← IO.getStdout).flush
  let mut sat := 0
  let mut unsat := 0
  let mut bits := 0
  for seed in List.range 50 do
    let n := seed%3+1
    let f := randomFormula n (seed+1)
    let truth := (ParityProjection.words n).any (fun a => formulaSat a f)
    match Trace.generateTrace f with
    | none =>
      unless truth do throw (IO.userError "missed refutation")
      sat := sat+1
    | some w =>
      unless !truth && Trace.verify (formulaCode f) w && Trace.verifyComplement (formulaCode f) w do
        throw (IO.userError "encoded rectangular proof")
      let some (ss,g) := ResolutionProof.generate f | throw (IO.userError "missing original trace")
      unless w==Trace.encodeChecked f ss g &&
        w.length≤Trace.traceCap (2*(formulaCode f).length+(encodeProof 0 ss).length) do
        throw (IO.userError "proof expansion bound")
      unsat := unsat+1
      bits := bits+w.length
  IO.println s!"50 random formulas: {sat} SAT, {unsat} UNSAT, {bits} total proof bits"
  (← IO.getStdout).flush
  for n in [0,1,2,3,4] do
    let f := wideConflict n
    let ss := wideProof n
    let some g := ResolutionProof.run f ss | throw (IO.userError "wide run")
    let w := Trace.encodeChecked f ss g
    unless Trace.verify (formulaCode f) w do throw (IO.userError "wide trace")
    unless !Trace.verify (formulaCode f) (w++[true]) do throw (IO.userError "extra bits")
    unless !Trace.verify (formulaCode f) (w.take (w.length-1)) do throw (IO.userError "truncation")
    IO.println s!"wide {n}: q={Trace.chooseQ f ss}, {w.length} trace bits, {ss.length} resolution steps"
    (← IO.getStdout).flush
  let f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
  let some w := Trace.generateTrace f | throw (IO.userError "unit proof")
  let s := Trace.readShape w
  let start := (encodeNats [s.q,s.m,s.d]).length
  let rowStart := start+s.origSize
  let rowBit := w[rowStart]?.getD false
  let corrupted := w.take rowStart++[!rowBit]++w.drop (rowStart+1)
  unless !Trace.verify (formulaCode f) corrupted do throw (IO.userError "changed initial row")
  let childStart := rowStart+2*s.width*s.m
  let childBit := w[childStart]?.getD false
  let corruptedChild := w.take childStart++[!childBit]++w.drop (childStart+1)
  unless !Trace.verify (formulaCode f) corruptedChild do throw (IO.userError "changed derived row")
  let ss : List Step := [⟨0,2,1⟩]
  let fake := Trace.encode (Trace.chooseQ f ss) f ss
    ((f++[[]]).map (Mask.encodeRow (Trace.chooseQ f ss+1)))
  unless !Trace.verify (formulaCode f) fake do throw (IO.userError "future reference")
  unless !Trace.verify (formulaCode ([[⟨0,true⟩]] : Formula)) w do
    throw (IO.userError "different input")
  IO.println "Corrupted rows, truncations, future references, and mismatched input rejected."
