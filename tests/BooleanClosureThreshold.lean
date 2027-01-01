import PvsNP.BooleanClosureThreshold

open PvsNP PvsNP.CNF BooleanPolynomial BooleanPolynomial.Calculus
open BooleanPolynomial.Calculus.Closure

-- A small direct kernel computation agrees with the uniform proof.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
example : detect 5 2 (chain 2)=false := by decide

def makeEdges (n seed : Nat) : List Edge :=
  ((List.range n).flatMap fun i => ((List.range n).filter fun j => i<j).map fun j =>
    (⟨i,(seed+i*17+j*41)%3==0⟩,⟨j,(seed*13+i*7+j*23)%5≤1⟩)).filter
      fun e => (e.1.index*11+e.2.index*17+seed*37)%5!=0

def main : IO Unit := do
  for k in [2,3,4,8] do
    let n := 2*k+1
    let f := chain k
    let es := cycleEdges k
    let ps := edgeRows n es
    let start ← IO.monoMsNow
    unless round n 2 ps==ps && !(detect n 2 f) &&
      Calculus.verify n 3 f (chainProof k) do
      throw (IO.userError s!"threshold failed at {n} variables")
    IO.println s!"{n} variables, {f.length} clauses: degree-2 span fixed and no refutation; degree-3 proof checked in {(← IO.monoMsNow)-start} ms"
    (← IO.getStdout).flush
  for k in [16,64,128] do
    let n := 2*k+1
    unless Calculus.verify n 3 (chain k) (chainProof k) do
      throw (IO.userError "larger degree-three proof")
    IO.println s!"{n} variables: degree-three proof checked, {(chainProof k).length} lines (degree-two obstruction follows from theorem)"
  let mut sat := 0
  let mut unsat := 0
  for seed in List.range 60 do
    let n := seed%4+2
    let es := makeEdges n seed
    let f := edgesCNF es
    let ps := edgeRows n es
    unless round n 2 ps==ps && !(detect n 2 f) do
      throw (IO.userError "simple-edge obstruction")
    if (ParityProjection.words n).any (fun a => formulaSat a f) then sat := sat+1 else unsat := unsat+1
  IO.println s!"60 signed simple-edge formulas: {sat} SAT, {unsat} UNSAT; all degree-two spaces fixed."
  unless detect 3 2 (chain 1) do throw (IO.userError "repeated edge counterexample")
  IO.println "Repeated-edge chain k=1 has a degree-two refutation, confirming the hypothesis matters."
