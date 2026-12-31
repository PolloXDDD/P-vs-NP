import PvsNP.AlphabetMachineClasses

open PvsNP PvsNP.Simulation

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def outward (i : Nat) : Move :=
  if i%3==0 then .left else if i%3==1 then .right else .stay

def inward (i : Nat) : Move :=
  if i%3==0 then .right else if i%3==1 then .left else .stay

/-- First write input/certificate components, walk in opposite
directions, write markers in neighboring cells, return, and read
the original cells. Both read-only heads also leave and return. -/
def exampleMachine (r : Nat) : MultiMachine r where
  q := 3
  start := 0
  transition s a b rs :=
    if s.val==0 then .step 1 (fun j => if j.val%2==0 then a else b) .right .left
      (fun j => outward j.val)
    else if s.val==1 then
      if b.isSome then .halt false
      else .step 2 (fun _ => some true) .left .right (fun j => inward j.val)
    else .halt (a==some true && b==some false &&
      (List.finRange r).all (fun j => rs j==
        (if j.val%3==2 then some true else if j.val%2==0 then a else b)))

def words : List Bits := [[],[false],[true],[true,false],[false,true,true],[true,true,false,true]]

def expect (x w : Bits) : Bool := x.head?==some true && w.head?==some false

inductive Quad where
  | blank | red | green | blue
  deriving DecidableEq, BEq, Repr

instance : Listed Quad := ⟨[.blank,.red,.green,.blue],by intro a; cases a <;> simp⟩

def quadEncode : Quad → Bool → Symbol
  | .blank,_ => none
  | .red,false => some true
  | .red,true => none
  | .green,false => none
  | .green,true => some true
  | .blue,_ => some true

def quadDecode (w : Bool → Symbol) : Quad :=
  match w false==some true,w true==some true with
  | false,false => .blank
  | true,false => .red
  | false,true => .green
  | true,true => .blue

def quadCodec : AlphabetTracks.Codec Quad Bool Quad.blank :=
  ⟨quadEncode,quadDecode,by intro a; cases a <;> rfl,by intro j; rfl⟩

def alphabetExample (r : Nat) : AlphabetMachine Quad r where
  q := 3
  start := 0
  blank := .blank
  transition s a b rs :=
    if s.val==0 then .step 1 (fun j => if j.val%2==0 then .red else .blue)
      .right .left (fun j => outward j.val)
    else if s.val==1 then
      if b.isSome then .halt false
      else .step 2 (fun _ => .green) .left .right (fun j => inward j.val)
    else .halt (a==some true && b==some false &&
      (List.finRange r).all (fun j => rs j==
        (if j.val%3==2 then .green else if j.val%2==0 then .red else .blue)))

/-- A computable pair-alphabet source used to exercise the exact
four-query physical block simulation with two input heads. -/
def pairExample : ReadTwo.Wide (Fin 3) (Bool × Bool) where
  start := 0
  blank := (false,false)
  table s p cell :=
    if s.val==0 then .inr (1,(p.1.getD false,p.2.getD false),(.right,.left),.left)
    else if s.val==1 then
      if p.2.isSome then .inl false else .inr (2,(true,true),(.left,.right),.right)
    else .inl (cell==(true,false) && p.1==some true && p.2==some false)

def main : IO Unit := do
  let mut checks := 0
  let mut sweepChecks := 0
  let mut alphabetChecks := 0
  let mut alphabetSweep := 0
  for r in [0,1,2,3,8,16,32] do
    let m := exampleMachine r
    let p := Stacks.MultiTape.verifierProgram m
    let d := Stacks.MultiTape.program m
    for x in words do
      for w in words do
        for n in List.range 6 do
          let actual := m.eval x w n
          let want := if n<3 then none else some (expect x w)
          unless actual==want do throw (IO.userError s!"source r={r} n={n}")
          unless p.eval x w n==actual && d.eval x n==m.eval x [] n do
            throw (IO.userError "multi-stack simulation")
          checks := checks+1
          if r≤8 then
            let budget := n*(2*n+2)
            unless (ReadTwo.Stacks.Sweep.machine p).eval x w budget==actual &&
              (Stacks.Sweep.machine d).eval x budget==m.eval x [] n do
              throw (IO.userError "sweep simulation")
            sweepChecks := sweepChecks+1
    say s!"{r} work tapes: all source and stack checks passed"
  for r in [0,1,2,3,8] do
    let m := alphabetExample r
    let p := AlphabetTracks.program m quadCodec
    for x in words do
      for w in words do
        for n in List.range 6 do
          let actual := m.eval x w n
          let want := if n<3 then none else some (expect x w)
          unless actual==want && p.eval x w n==actual do
            throw (IO.userError "finite-alphabet tracks")
          alphabetChecks := alphabetChecks+1
          if r≤3 then
            unless (ReadTwo.Stacks.Sweep.machine p).eval x w (n*(2*n+2))==actual do
              throw (IO.userError "finite-alphabet sweep")
            alphabetSweep := alphabetSweep+1
  let mut pairChecks := 0
  for x in words do
    for w in words do
      for n in List.range 7 do
        let want := if n<3 then none else some (expect x w)
        unless pairExample.eval x w n==want && pairExample.halve.eval x w (4*n)==want do
          throw (IO.userError "two-input pair encoding")
        pairChecks := pairChecks+1
  say s!"{checks} multitape cases; {sweepChecks} physical-sweep cases (each two modes)"
  say s!"{alphabetChecks} four-symbol cases; {alphabetSweep} alphabet sweeps; {pairChecks} paired-alphabet checks"
