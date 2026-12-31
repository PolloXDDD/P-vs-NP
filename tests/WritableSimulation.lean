import PvsNP.WritableMachineClasses

open PvsNP PvsNP.Simulation

inductive Quad where
  | blank | red | green | blue
  deriving DecidableEq, BEq, Repr

def encodeQuad : Quad → Bool → Symbol
  | .blank,_ => none
  | .red,false => some true
  | .red,true => none
  | .green,false => none
  | .green,true => some true
  | .blue,_ => some true

def decodeQuad (w : Bool → Symbol) : Quad :=
  match w false==some true,w true==some true with
  | false,false => .blank
  | true,false => .red
  | false,true => .green
  | true,true => .blue

def quadCodec : AlphabetTracks.Codec Quad Bool Quad.blank :=
  ⟨encodeQuad,decodeQuad,by intro a; cases a <;> rfl,by intro j; rfl⟩

/-- Compare the loaded words, overwrite matched cells, and rewind both
heads to the negative blank. Other work tapes move independently. -/
def compareMachine (r : Nat) : WritableMachine Quad (r+2) where
  q := 2
  start := 0
  blank := .blank
  bit b := if b then .red else .green
  inputTape := ⟨r+1,by omega⟩
  certTape := 0
  distinct := by intro h; have e := congrArg Fin.val h; simp at e
  transition s rs :=
    let x := rs ⟨r+1,by omega⟩
    let w := rs 0
    if s.val==0 then
      if x != w then .halt false
      else if x==.blank then
        .step 1 rs (fun j => if j.val==0 || j.val==r+1 then .left else .right)
      else .step 0 (fun _ => .blue) (fun j => if j.val==0 || j.val==r+1 then .right else .left)
    else if x==.blank && w==.blank then .halt true
    else if x==.blue && w==.blue then
      .step 1 rs (fun j => if j.val==0 || j.val==r+1 then .left else .right)
    else .halt false

def words : List Bits := [[],[false],[true],[true,false],[false,true,true],[true,true,false,true]]

def comparisonClock : Bits → Bits → Nat
  | [],[] => 2
  | a::as,b::bs => if a==b then if as==bs then 2*as.length+4 else comparisonClock as bs+1 else 1
  | _,_ => 1

def source : Machine where
  q := 3
  start := 0
  transition s a b v :=
    if s.val==0 then .step 1 a .right .left .right
    else if s.val==1 then .step 2 b .left .right .left
    else .halt (a==some true && b==some false && v==some true)

def main : IO Unit := do
  let mut cases := 0
  let mut sweeps := 0
  for r in [0,1,2,6,14,30] do
    let m := compareMachine r
    let p := WritableLoad.program m quadCodec
    for x in words do
      for w in words do
        for n in List.range 12 do
          let actual := m.eval x w n
          let want := if n<comparisonClock x w then none else some (x==w)
          unless actual==want do throw (IO.userError s!"source {r} {x} {w} {n}: {actual} vs {want}")
          let b := WritableLoad.budget x w n
          unless p.eval x w b==actual do throw (IO.userError "preloaded stack comparison")
          cases := cases+1
          if r≤1 && x.length≤1 && w.length≤1 && (n==0 || n==4) then
            unless (ReadTwo.Stacks.Sweep.machine p).eval x w (b*(2*b+2))==actual do
              throw (IO.userError "preloaded sweep comparison")
            sweeps := sweeps+1
    IO.println s!"{r+2} writable tapes passed"
    (← IO.getStdout).flush
  let long := List.replicate 6 true
  let m := compareMachine 0
  let b := WritableLoad.budget long long 14
  unless (WritableLoad.program m quadCodec).eval long long b==some true do
    throw (IO.userError "long loaded pair")
  let mut reverse := 0
  for x in words do
    for w in words do
      for n in List.range 9 do
        let want := if n<3 then none else some (x.head?==some true && w.head?==some false)
        unless source.eval x w n==want && source.toWritable.eval x w n==want do
          throw (IO.userError "reverse embedding")
        reverse := reverse+1
  IO.println s!"{cases} loaded-source/stack checks, {sweeps} charged sweeps, {reverse} reverse checks"
  IO.println s!"6-bit input + 6-bit certificate: 14 source queries + 29 preload queries = {b} abstract queries"
