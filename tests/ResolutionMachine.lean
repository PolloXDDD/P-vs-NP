import PvsNP.ResolutionLocalMachine
import PvsNP.ResolutionGenerate
import PvsNP.CNFSyntaxMachine

open PvsNP PvsNP.CNF
open PvsNP.CNF.ResolutionProof
open PvsNP.CNF.ResolutionProof.Mask (encodeRow rowBits dbBits header localCheck)
open PvsNP.CNF.BooleanPolynomial (formulaSat)
open PvsNP.CNF.BooleanPolynomial.Refutation (wideConflict)

def randomStep (s : Nat) : Nat := (1664525*s+1013904223)%4294967296

def randomFormula (n seed : Nat) : Formula := Id.run do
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

def twoCode : Printer.Code :=
  .test 0 (some true)
    (.test 1 (some false) (.assign 2 (.cons true 3)) (.assign 2 .clear))
    (.assign 2 .clear)

def main : IO Unit := do
  let mut canonical := 0
  let mut malformed := 0
  for n in List.range 12 do
    for x in ParityProjection.words n do
      let p := Decode.decodeFormula x
      unless Syntax.machine.eval x [] (n+1)==some p.isSome &&
        Syntax.machine.eval x [true,false] (n+1)==some p.isSome do
        throw (IO.userError "syntax machine")
      match p with
      | none =>
        malformed := malformed+1
        unless verifyComplement x [] do throw (IO.userError "malformed complement")
      | some f =>
        canonical := canonical+1
        unless formulaCode f==x do throw (IO.userError "parser reconstruction")
  IO.println s!"all {canonical+malformed} words through length 11: {canonical} canonical, {malformed} malformed; five-state machine agrees"
  (← IO.getStdout).flush
  let mut sat := 0
  let mut unsat := 0
  let mut steps := 0
  for seed in List.range 200 do
    let width := seed%5+1
    let f := randomFormula width (seed+1)
    let x := formulaCode f
    unless Decode.decodeFormula x==some f do throw (IO.userError "formula roundtrip")
    let truth := (ParityProjection.words width).any (fun a => formulaSat a f)
    match generateComplement x with
    | none =>
      unless truth do throw (IO.userError "missing complement certificate")
      sat := sat+1
    | some w =>
      unless !truth && verifyComplement x w && Mask.verifyWord f w do
        throw (IO.userError "complement certificate")
      unsat := unsat+1
      let some (_,ss) := decodeProof w | throw (IO.userError "proof decode")
      let mut db := f.map (encodeRow width)
      for s in ss do
        let some g := Mask.step width db s | throw (IO.userError "mask step")
        let some child := g.getLast? | throw (IO.userError "child")
        let h := header width db.length s
        let w := dbBits db++rowBits child
        unless localCheck h w do throw (IO.userError "local inference")
        unless !localCheck (h++[true]) w && !localCheck h (w++[true]) do
          throw (IO.userError "invalid word accepted")
        if let b::bs := rowBits child then
          unless !localCheck h (dbBits db++(!b)::bs) do
            throw (IO.userError "wrong child accepted")
        db := g
        steps := steps+1
  IO.println s!"200 generated formulas: {sat} SAT, {unsat} UNSAT, {steps} local steps checked against emitted rows"
  (← IO.getStdout).flush
  for n in [0,1,8,32,128,256] do
    unless Mask.verify n (wideConflict n) (wideProof n) do
      throw (IO.userError "fixed mask wide refutation")
    IO.println s!"wide {n}: fixed row length {2*n}, {n} resolution steps"
  let mut two := 0
  for x in [[],[true],[false],[true,false]] do
    for w in [[],[true],[false],[false,true]] do
      let p := Printer.preloadTwo twoCode 3 2
      let expect := x.head?==some true && w.head?==some false
      unless p.eval x w (2*(x.length+w.length)+5+3)==some expect do
        throw (IO.userError "two-register loader/dispatch")
      two := two+1
  IO.println s!"{two} independent two-input compiled program cases"
