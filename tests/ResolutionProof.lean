import PvsNP.ResolutionDAGBounds

open PvsNP PvsNP.CNF PvsNP.CNF.BooleanPolynomial
open PvsNP.CNF.BooleanPolynomial.Refutation (wideConflict)
open PvsNP.CNF.ResolutionProof

def randomStep (s : Nat) : Nat := (1664525*s+1013904223)%4294967296

def randomFormula (n : Nat) (seed : Nat) : Formula := Id.run do
  let mut s := seed
  let mut f : Formula := []
  for _ in List.range (seed%10) do
    s := randomStep s
    let k := (s/65536)%5
    let mut c : Clause := []
    for _ in List.range k do
      s := randomStep s
      c := ⟨(s/65536)%n,(s/4096)%2==1⟩::c
    f := c::f
  return f

def chargeCap (f : Formula) (w : Bits) : Nat :=
  let n := (formulaCode f).length
  let m := w.length
  2*m+1+n+m*((m+4)*(n+m)+10*m+3)+n+m

def checkCase (f : Formula) (n : Nat) : IO (Bool × Nat × Nat) := do
  let assignments := ParityProjection.words n
  let sat := assignments.any (fun a => formulaSat a f)
  match generateWord f with
  | none =>
    unless sat do throw (IO.userError "UNSAT proof generation failed")
    return (true,0,0)
  | some w =>
    unless !sat && verifyWord f w && wordCharge f w≤chargeCap f w do
      throw (IO.userError "generated proof or charge mismatch")
    let some (cap,ss) := decodeProof w | throw (IO.userError "proof word parse")
    unless cap+1+3*ss.length≤w.length do throw (IO.userError "decoded bounds")
    let some (g,gs) := compile f ss | throw (IO.userError "DAG compilation")
    unless gs.length==ss.length && factorLiterals gs≤cap*ss.length do
      throw (IO.userError "DAG size accounting")
    for a in assignments do
      unless evalGates a (f.map (falseVal a)) gs==some (g.map (falseVal a)) do
        throw (IO.userError "DAG pointwise evaluation")
    return (false,ss.length,assignments.length)

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut steps := 0
  let mut evals := 0
  for seed in List.range 240 do
    let n := seed%5+1
    let f := randomFormula n (seed+1)
    let (b,s,e) ← checkCase f n
    if b then sat := sat+1 else unsat := unsat+1
    steps := steps+s
    evals := evals+e
  -- Specific contradictions without initial empty clauses, repeated
  -- pivots, tautologies, and a satisfiable control case.
  for f in [
      ([[⟨0,true⟩,⟨0,true⟩],[⟨0,false⟩]] : Formula),
      [[⟨0,true⟩,⟨1,true⟩],[⟨0,false⟩,⟨1,true⟩],[⟨1,false⟩]],
      [[⟨0,true⟩,⟨0,false⟩],[⟨1,true⟩]],
      [[⟨0,true⟩,⟨1,true⟩],[⟨0,true⟩,⟨1,false⟩],
       [⟨0,false⟩,⟨1,true⟩],[⟨0,false⟩,⟨1,false⟩]]] do
    let (_,s,e) ← checkCase f 2
    steps := steps+s
    evals := evals+e
  let bad : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
  unless verifyWord bad (encodeProof 1 [⟨0,0,1⟩]) do throw (IO.userError "single resolution")
  for w in [[],[true],[false,true],[false,false],
      encodeProof 0 [⟨0,0,1⟩],encodeProof 1 [⟨0,1,0⟩],
      encodeProof 1 [⟨0,2,1⟩],encodeProof 1 [⟨0,0,0⟩],
      encodeProof 1 [⟨1,0,1⟩],encodeProof 1 [⟨0,0,1⟩,⟨0,2,1⟩]] do
    unless !verifyWord bad w do throw (IO.userError "malformed/invalid proof accepted")
  IO.println s!"240 random formulas: {sat} SAT, {unsat} UNSAT; {steps} generated resolution steps; {evals} DAG assignment comparisons including four fixed cases."
  (← IO.getStdout).flush
  for n in [0,1,2,4,8,16,32,64,128,256] do
    let f := wideConflict n
    let ss := wideProof n
    let w := encodeProof n ss
    let some (g,gs) := compile f ss | throw (IO.userError "wide compilation")
    unless verifyWord f w && ss.length==n && 2*factorLiterals gs==n*(n-1) &&
      w.length≤n+1+n*(3*(2*n+1)+3) && wordCharge f w≤chargeCap f w do
      throw (IO.userError "wide proof checks")
    for a in [List.replicate n false,List.replicate n true] do
      unless evalGates a (f.map (falseVal a)) gs==some (g.map (falseVal a)) do
        throw (IO.userError "wide DAG output")
    IO.println s!"wide n={n}: {ss.length} steps, {factorLiterals gs} factored literals, {w.length} proof bits, charge {wordCharge f w}"
    (← IO.getStdout).flush
