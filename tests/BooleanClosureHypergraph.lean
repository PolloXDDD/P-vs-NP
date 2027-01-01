import PvsNP.BooleanClosureHypergraphExamples

open PvsNP PvsNP.CNF BooleanPolynomial BooleanPolynomial.Calculus
open BooleanPolynomial.Calculus.Closure

def chooseLists : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | _,[] => []
  | k+1,x::xs => (chooseLists k xs).map (x::·)++chooseLists (k+1) xs

def sample (n d seed : Nat) : Formula :=
  ((chooseLists d (List.range n)).filter fun is => (is.sum*37+seed*13)%5!=0).map
    fun is => is.map fun i => ⟨i,(i*17+seed*31+is.sum*11)%3==0⟩

def main : IO Unit := do
  for k in [1,2,3,4] do
    let (n,f) := family k
    let d := k+1
    unless f.length==factorial (k+2) && n+1==f.length &&
      f.all (fun c => c.length==d && (c.map Literal.index).eraseDups.length==d &&
        c.all (fun l => l.index<n)) &&
      (f.map (hyperKey n)).eraseDups.length==f.length do
        throw (IO.userError "family shape")
    IO.println s!"width {d}: {n} variables, {f.length} distinct uniform clauses; UNSAT and no degree-{d} proof by theorem"
  let (n,f) := family 1
  unless !(detect n 2 f) && !(ParityProjection.words n).any (fun w => formulaSat w f) do
    throw (IO.userError "small lifted instance")
  let mut sat := 0
  let mut unsat := 0
  for seed in List.range 24 do
    let n := seed%4+2
    let d := seed%n+1
    let f := sample n d seed
    unless round n d (hyperRows n f)==hyperRows n f && !(detect n d f) do
      throw (IO.userError "uniform closure")
    if (ParityProjection.words n).any (fun w => formulaSat w f) then sat := sat+1 else unsat := unsat+1
  IO.println s!"24 simple uniform CNFs of varying width: {sat} SAT, {unsat} UNSAT; every original span fixed."
