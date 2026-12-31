import PvsNP.BooleanRefutationLower

open PvsNP PvsNP.CNF PvsNP.CNF.BooleanPolynomial
open PvsNP.CNF.BooleanPolynomial.Refutation

def randomStep (s : Nat) : Nat := (1664525*s+1013904223)%4294967296

def randomFormula (n : Nat) (seed : Nat) : Formula := Id.run do
  let mut s := seed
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
  unless !(Refutation.verify 0 [[⟨1,true⟩]] [constant 0 1]) do
    throw (IO.userError "out-of-range literal")
  let mut sat := 0
  let mut unsat := 0
  for seed in List.range 240 do
    let n := seed%5+1
    let f := randomFormula n (seed+1)
    let truth := (ParityProjection.words n).any (fun a => formulaSat a f)
    let hs := telescoping n f
    unless Refutation.verify n f hs== !truth do throw (IO.userError s!"certificate {seed}")
    unless !(Refutation.check n f (List.replicate f.length [])) do
      throw (IO.userError "zero certificate")
    unless !(Refutation.check n f (constant n 1::hs)) do
      throw (IO.userError "unaligned certificate")
    let raw := rawResidual n f hs
    let cap := 2^width f*terms hs+1
    unless checkerCharge n f hs≤literals f*(2^width f+testCap (width f))+2^width f*terms hs+cap^2+cap do
      throw (IO.userError "total checker charge")
    unless raw.length≤cap && normalizationTests raw≤cap^2+cap do
      throw (IO.userError "cost bounds")
    if truth then sat := sat+1 else unsat := unsat+1
  for n in List.range 9 do
    let f := wideConflict n
    let hs := optimal n
    unless Refutation.verify n f hs && terms hs==2^n do throw (IO.userError s!"exact minimum {n}")
    let raw := rawResidual n f hs
    IO.println s!"n={n}, clauses={f.length}, optimal terms={terms hs}, raw terms={raw.length}, normalization tests={normalizationTests raw}"
    (← IO.getStdout).flush
  IO.println s!"{sat} satisfiable and {unsat} unsatisfiable random cases checked; all invalid certificates rejected."
