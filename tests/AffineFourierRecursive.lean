import PvsNP.AffineFourierMemoRepeat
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
    for _ in List.range ((seed+j)%5) do
      let mut ms := []
      for _ in List.range n do
        state := (1664525*state+1013904223)%4294967296
        ms := ((state/65536)%2==1)::ms
      state := (1664525*state+1013904223)%4294967296
      c := ((ms,(state/256)%2==1),(state/65536)%2==1)::c
    f := c::f
  return f

def mask (n i : Nat) : Bits := (List.range n).map (·==i)
def rotatedMask (n i : Nat) : Bits :=
  (List.range n).map fun j => j==i || (i>0 && j==i-1)
def literal (n i : Nat) (rot sign : Bool) : FormLiteral :=
  ((if rot then rotatedMask n i else mask n i,false),sign)

def path (n : Nat) (rot : Bool) : FormCNF :=
  (List.range (n-1)).map fun j => [literal n j rot true,literal n (j+1) rot true]
def hub (n : Nat) (rot : Bool) : FormCNF :=
  (List.range (n-1)).map fun j => [literal n 0 rot true,literal n (j+1) rot true]
def grid (side : Nat) (rot : Bool) : FormCNF :=
  let n := side*side
  (List.range n).flatMap fun i =>
    (if i%side+1<side then [[literal n i rot true,literal n (i+1) rot true]] else [])++
    (if i+side<n then [[literal n i rot true,literal n (i+side) rot true]] else [])

def fib (n : Nat) : Nat := ((List.range n).foldl (fun (a,b) _ => (b,a+b)) (0,1)).1

def check (n : Nat) (f : FormCNF) (want : Nat) (z : Solved) : IO Unit := do
  unless z.count==want do throw (IO.userError s!"count {z.count} != {want}")
  match z.witness with
  | none => unless want==0 do throw (IO.userError "missing witness")
  | some w =>
    unless want>0 && w.length==n && testForms f w do throw (IO.userError "invalid witness")

def checkMemo (n : Nat) (t : ClauseTree) (fuel want : Nat) (strong : Bool) : IO MemoMeasured := do
  let z := memoRecursive strong fuel n t
  check n t.flatten want z.solved
  unless z.queries≤recursiveProfile fuel n t do throw (IO.userError "memo increased charge")
  return z

def benchmark (label : String) (n : Nat) (t : ClauseTree) (want : Nat) : IO Unit := do
  let f := t.flatten
  let fuel := t.nodes
  let charge := recursiveProfile fuel n t
  let start ← IO.monoMsNow
  let z ← checkMemo n t fuel want false
  let zz ← checkMemo n t fuel want true
  let stop ← IO.monoMsNow
  say s!"{label}: n={n}, clauses={f.length}, #SAT={want}, baseline profile={charge}, weak={z.queries} ({z.hits} hits), strong={zz.queries} ({zz.hits} hits), elapsed={stop-start}ms"

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut cases := 0
  let mut raw := 0
  let mut weak := 0
  let mut strong := 0
  let mut hits := 0
  let mut keyChecks := 0
  for seed in List.range 100 do
    let n := 2+seed%6
    let f0 := randomForms (seed+4903) n (1+seed%8)
    let f := if seed%4==0 then f0 else f0.filter (fun c => !c.isEmpty)
    let t := balancedTree f
    let want := ((words n).filter (testForms f)).length
    if want>0 then sat := sat+1 else unsat := unsat+1
    let fuels := if seed<15 then [0,1,2,t.nodes] else [t.nodes]
    for fuel in fuels do
      let q := recursiveEnum fuel n t
      unless q.count==want && q.queries==recursiveProfile fuel n t do
        throw (IO.userError "uncompressed count/profile")
      check n f want (recursiveFiberSolve true fuel n t)
      let a ← checkMemo n t fuel want false
      let b ← checkMemo n t fuel want true
      cases := cases+1
      raw := raw+q.queries
      weak := weak+a.queries
      strong := strong+b.queries
      hits := hits+a.hits+b.hits
    if seed<20 then
      match t with
      | .node l r =>
        let some p := fiberPlan n l.flatten r.flatten | throw (IO.userError "fiber plan")
        let ws := words (pivotCount p)
        let z := memoFibers true p l r (memoEnumLeaf p.freeCount ∘ ClauseTree.flatten) ws []
        let distinct := (queriedKeys true p l r ws).eraseDups.length
        unless z.2.length==distinct do throw (IO.userError "distinct key accounting")
        check n f want z.1.solved
        keyChecks := keyChecks+1
      | _ => pure ()
    if seed%25==24 then say s!"random {seed+1}/100"
  say s!"random 100 SAT={sat} UNSAT={unsat}; {cases} depth cases, uncompressed queries={raw}, weak={weak}, strong={strong}, total hits={hits}, direct distinct-key checks={keyChecks}"
  for rot in [false,true] do
    for n in [8,16,24,32] do
      let f := path n rot
      benchmark s!"path rotated={rot}" n (balancedTree f) (fib (n+2))
    for n in [16,32,64] do
      let f := hub n rot
      benchmark s!"hub rotated={rot}" n (balancedTree f) (2^(n-1)+1)
  for side in [3,4] do
    let n := side*side
    let want := if side==3 then 63 else 1234
    for rot in [false,true] do
      benchmark s!"grid {side} rotated={rot}" n (balancedTree (grid side rot)) want
  for m in [8,32,64] do
    let n := 16
    let f := List.replicate m [literal n 0 true true]
    benchmark "duplicate unit clauses" n (balancedTree f) (2^(n-1))
  let t := repeatLeaf 8 (unitClause [true])
  let z ← checkMemo 16 t 8 (2^15) true
  unless z.queries≤2 && recursiveProfile 8 16 t==512 do throw (IO.userError "repeat theorem example")
  say s!"perfect repeated first unit: clauses={t.flatten.length}, uncompressed=512, memo={z.queries}, count={z.solved.count}"
