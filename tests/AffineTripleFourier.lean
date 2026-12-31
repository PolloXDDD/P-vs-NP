import PvsNP.AffineFourierProjected

open PvsNP PvsNP.CNF ParityProjection Affine
namespace T
export PvsNP.CNF.Affine.Union.Triple (prepareTriple tripleCount hubCount hubRow onceCost loopCost)
end T
namespace F
export PvsNP.CNF.Affine.Fourier (count decide numerator rowProduct formulaProduct zeroMode projectedCount trace prune keep suffixKernel)
end F

def mask (n i : Nat) : Bits := (List.range n).map (· == i)
def hubFamily (n k : Nat) : FormCNF :=
  (List.range (2^k-1)).map fun j =>
    [((mask n 0,false),true),(((List.range n).map fun i => i>0 && (j+1).testBit (i-1),false),true)]

def independentHub (n m : Nat) : FormCNF :=
  (List.range m).map fun j => [((mask n 0,false),true),((mask n (j+1),false),true)]

def randomForms (seed n m : Nat) : FormCNF := Id.run do
  let mut state := seed
  let mut f := []
  for j in List.range m do
    let mut c := []
    for _ in List.range (1+(seed+j)%4) do
      let mut ms := []
      for _ in List.range n do
        state := (1664525*state+1013904223)%4294967296
        ms := ((state/65536)%2==1)::ms
      state := (1664525*state+1013904223)%4294967296
      c := ((ms,false),(state/65536)%2==1)::c
    f := c::f
  return f

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def checkHub (n k : Nat) : IO Unit := do
  let f := hubFamily n k
  let m := f.length
  let es := Union.events n f
  unless es.length==m do throw (IO.userError "unexpected dominance contraction")
  let cost := T.onceCost n es
  let some (p::rest) := Union.Triple.once n es | throw (IO.userError "no triple merge")
  unless p.key.free==n-1 && rest.length+3==m do
    throw (IO.userError "wrong inferred half")
  let some q := T.prepareTriple n [] f | throw (IO.userError "lost SAT")
  unless q.1.key.free==n-1 && q.2.isEmpty do throw (IO.userError "triple inference incomplete on hub")
  let expected : Int := 2^(n-1)
  unless T.tripleCount n [] f==expected && T.hubCount n [] f==expected do
    throw (IO.userError "incorrect hub count")
  let spec := F.numerator n [] f
  unless spec.length==2 && F.count n [] f==expected do
    throw (IO.userError "incorrect Fourier compression")
  say s!"dependent hub n={n}, k={k}, m={m}: first triple tests={cost}, residual events={q.2.length}, dimension={q.1.key.free}, spectral terms={spec.length}, #SAT={expected}"

def checkIndependent (n m : Nat) : IO Unit := do
  let f := independentHub n m
  let some r := T.hubRow (Union.events n f) | throw (IO.userError "missing common row")
  let some q := T.prepareTriple n [r] f | throw (IO.userError "branch is SAT")
  unless q.1.key.free==n-m-1 && q.2.isEmpty do throw (IO.userError "nonempty residual")
  let expected : Int := 2^(n-1)+2^(n-m-1)
  unless T.hubCount n [] f==expected do throw (IO.userError "incorrect independent hub")
  let tr := F.trace n f (F.prune (F.keep (F.suffixKernel n f)) (F.rowProduct n []))
  let peak := (tr.map List.length).foldl max 0
  unless peak≤2 && F.projectedCount n [] f==expected do throw (IO.userError "bad projected hub")
  say s!"independent hub n={n}, m={m}: residual events={q.2.length}, inside dimension={q.1.key.free}, projected spectral peak={peak}, #SAT={expected}"

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut spectra := 0
  let mut maximum := 0
  let mut hubs := 0
  for seed in List.range 120 do
    let n := 2+seed%5
    let f := randomForms (seed+119) n (1+seed%8)
    let rs : System := if seed%4==0 then [(mask n 0,seed%2==0)] else []
    let expected := ((words n).filter fun a => systemTest rs a && testForms f a).length
    let want := Int.ofNat expected
    unless T.tripleCount n rs f==want && T.hubCount n rs f==want &&
      F.count n rs f==want && F.projectedCount n rs f==want && F.decide n rs f==(expected>0) do
      throw (IO.userError s!"count mismatch seed={seed}")
    if expected>0 then sat := sat+1 else unsat := unsat+1
    if (T.hubRow (Union.events n f)).isSome then hubs := hubs+1
    let spec := F.numerator n rs f
    maximum := max maximum spec.length
    for a in words n do
      let expectedVal : Int := if systemTest rs a && testForms f a then 2^(rs.length+Fourier.degree f) else 0
      unless Fourier.eval a spec==expectedVal do throw (IO.userError "spectral evaluation mismatch")
    spectra := spectra+1
  say s!"random 120: SAT={sat}, UNSAT={unsat}, common rows={hubs}, Fourier checks={spectra}, max final terms={maximum}"
  checkHub 4 3
  checkHub 5 4
  checkHub 6 5
  checkHub 64 5
  checkHub 128 3
  checkIndependent 33 32
  checkIndependent 65 64
  say "All triple, hub and Fourier tests passed."
