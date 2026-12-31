import PvsNP.AffineFourierPeriodOrdinaryGate

open PvsNP PvsNP.CNF ParityProjection Affine Fourier

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def randomForms (seed n m : Nat) : FormCNF := Id.run do
  let mut state := seed
  let mut f := []
  for j in List.range m do
    let mut c := []
    for _ in List.range ((seed+j)%4) do
      let mut ms := []
      for _ in List.range n do
        state := (1664525*state+1013904223)%4294967296
        ms := ((state/65536)%2==1)::ms
      state := (1664525*state+1013904223)%4294967296
      c := ((ms,(state/256)%2==1),(state/65536)%2==1)::c
    f := c::f
  return f

def randomOrdinary (seed n m : Nat) : Formula := Id.run do
  let mut state := seed
  let mut f := []
  for j in List.range m do
    let mut c := []
    for _ in List.range ((seed+j)%4) do
      state := (1664525*state+1013904223)%4294967296
      c := ⟨state%n,(state/65536)%2==1⟩::c
    f := c::f
  return f

def allSat (n : Nat) (f : FormCNF) : Bool := (words n).any (testForms f)

def main : IO Unit := do
  let mut directions := 0
  let mut periods := 0
  let mut concreteWitnesses := 0
  let mut ordinaryChecks := 0
  for seed in List.range 80 do
    let n := 2+seed%4
    let f0 := randomForms (seed+3511) n (1+seed%4)
    let f := if seed%4==0 then f0 else f0.filter (fun c => !c.isEmpty)
    let ws := words n
    for k in ws do
      let actual := ws.any fun a => testForms f a != testForms f (addBits a k)
      let qs := periodQueries k f
      let q := periodInstance k f
      unless qs.length==f.length && q.length==f.length+degree f+1 &&
        degree q==3*degree f+f.length do throw (IO.userError "instance size")
      unless qs.any (allSat n)==actual && allSat (n+f.length) q==actual do
        throw (IO.userError "instance decision mismatch")
      directions := directions+1
      if !actual then periods := periods+1
      if seed<10 then
        match checkedNonperiod true n k f with
        | none => unless !actual do throw (IO.userError "missing counterexample")
        | some a =>
          unless actual && a.length==n && testForms f a && !testForms f (addBits a k) do
            throw (IO.userError "invalid counterexample")
          concreteWitnesses := concreteWitnesses+1
    let g0 := randomOrdinary (seed+7312) n (1+seed%4)
    let g := if seed%5==0 then g0 else g0.filter (fun c => !c.isEmpty)
    let gate := ordinaryGate g
    unless (formulaCode gate).length==(formulaCode g).length+2*literalCount g+5 do
      throw (IO.userError "gate code size")
    unless ((words (n+1)).all (fun a => BooleanPolynomial.formulaSat a gate==BooleanPolynomial.formulaSat (addBits a (gateFlip n)) gate))==
      !(ws.any (fun a => BooleanPolynomial.formulaSat a g)) do throw (IO.userError "ordinary gate reduction")
    for k in ws do
      let want := ws.any fun a => BooleanPolynomial.formulaSat a g != BooleanPolynomial.formulaSat (addBits a k) g
      let q := ordinaryPeriodInstance k g
      let N := (formulaCode g).length+k.length
      unless q.length==g.length+literalCount g+1 &&
          literalCount q==3*literalCount g+g.length &&
          (formulaCode q).length≤(2*N+4)*N+N+1 do throw (IO.userError "ordinary instance size")
      unless (words (n+g.length)).any (fun a => BooleanPolynomial.formulaSat a q)==want do
        throw (IO.userError "ordinary instance mismatch")
      ordinaryChecks := ordinaryChecks+1
  say s!"80 affine formulas, {directions} directions, {periods} periods, {concreteWitnesses} solver-extracted counterexamples; {ordinaryChecks} ordinary CNF instances"
  let mut pairChecks := 0
  for n in [0,1,2,3,4,5,6] do
    let ws := words n
    for v in ws do
      let f := twoPoint v
      unless f.length==n^2 do throw (IO.userError "pair formula size")
      for a in ws do
        unless testForms f a==((a==zeroWord n)||(a==v)) do throw (IO.userError "pair formula truth")
      for k in ws do
        unless (ws.all fun a => testForms f a==testForms f (addBits a k))==pairOracle v k do
          throw (IO.userError "pair oracle mismatch")
        pairChecks := pairChecks+1
  say s!"{pairChecks} pair-oracle directions checked exhaustively"
  for n in [1,4,8,12] do
    let ks := nonzeroWords n
    let t := exhaustivePeriodTree ks
    unless !t.run (zeroOracle n) && (t.trace (zeroOracle n)).length==2^n-1 do
      throw (IO.userError "exact query bound")
    let v := List.replicate n true
    unless t.run (pairOracle v) do throw (IO.userError "nonzero missed")
    say s!"oracle n={n}: {(t.trace (zeroOracle n)).length} queries on singleton"
  let ks := [[true,false,false],[false,true,false]]
  let f := zeroPoint 3
  unless (spanWords 3 ks).length==4 && (generatorInstances f ks).length==2 do
    throw (IO.userError "basis size")
  unless (generatorInstances f ks).any (allSat (f.length+3)) do
    throw (IO.userError "invalid basis accepted")
  let v := [true,false,true]
  let f := twoPoint v
  let ks := [v,zeroWord 3]
  unless (generatorInstances f ks).all (fun q => !allSat (f.length+3) q) &&
    (spanWords 3 ks).all (pairOracle v) do throw (IO.userError "valid basis rejected")
  say "generator certificates: invalid basis rejected, valid two-generator span accepted"
