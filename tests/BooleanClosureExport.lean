import PvsNP.BooleanClosureProofSize

open PvsNP PvsNP.CNF BooleanPolynomial BooleanPolynomial.Calculus
open BooleanPolynomial.Calculus.Closure
open ParityProjection (words)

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

def main : IO Unit := do
  let x := varPoly 2 0
  let y := varPoly 2 1
  let p := reduce (x++y)
  let q := reduce (x++y++constant 2 1)
  let rows := [p,q]
  let entries := [(0,p),(1,q)]
  let factor : Literal := ⟨1,false⟩
  let (ss,i) := realize rows.length 0 entries [true,true]
  let some out := replay 2 1 [] (ss++[.multiply i factor]) rows
    | throw (IO.userError "mixed combination replay failed")
  unless out.getLast? == some y do throw (IO.userError "mixed combination did not yield y")
  unless (replay 2 1 [] [.multiply 0 factor] rows).isNone &&
    (replay 2 1 [] [.multiply 1 factor] rows).isNone do
    throw (IO.userError "overflow guard did not reject individual products")
  IO.println "Mixed cancellation replay: add two source rows, multiply once, obtain y."

  let mut positive := 0
  let mut negative := 0
  let mut total := 0
  for seed in List.range 80 do
    let n := seed%3+1
    let f := randomCNF n seed
    let truth := (words n).any fun a => formulaSat a f
    for d in List.range (n+1) do
      let expected := detect n d f
      let proof := exportProof n d f
      unless proof.isSome == expected do throw (IO.userError s!"detector/export mismatch {seed} cap {d}")
      match proof with
      | none =>
        negative := negative+1
        unless d<n || truth do throw (IO.userError "full degree missing certificate")
      | some ss =>
        unless !truth && Calculus.verify n d f ss do throw (IO.userError "bad certificate")
        positive := positive+1
      total := total+1
  IO.println s!"{total} formula/cap pairs: {positive} exported and replayed refutations, {negative} absent certificates."
  for k in [1,2] do
    let n := 2*k+1
    let f := chain k
    let start ← IO.monoMsNow
    let some proof := exportProof n 3 f
      | throw (IO.userError "chain proof missing")
    let some rows := replay n 3 f proof [] | throw (IO.userError "chain replay")
    unless Calculus.verify n 3 f proof do throw (IO.userError "chain verification")
    IO.println s!"{n} variables, exported {proof.length} numbered steps, {rows.length} replayed rows, {(← IO.monoMsNow)-start} ms"
  unless !(exportProof 0 0 []).isSome && (exportProof 0 0 [[]]).isSome &&
    !(exportProof 1 1 [[⟨1,true⟩]]).isSome do
    throw (IO.userError "empty and out-of-bounds cases")
  IO.println "Empty input, empty clause and invalid variable bounds checked."
