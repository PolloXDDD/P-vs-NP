import PvsNP.AffineInferenceBounds

open PvsNP PvsNP.CNF ParityProjection Affine
abbrev UProblem := Union.Problem

def mask (n i : Nat) : Bits := (List.range n).map (· == i)
def var (n i : Nat) (b : Bool) : FormLiteral := ((mask n i,false),b)
def xorVar (n i j : Nat) (b : Bool) : FormLiteral :=
  (((List.range n).map fun k => k==i || k==j,false),b)

def randomForms (seed n m : Nat) : FormCNF := Id.run do
  let mut state := seed
  let mut f := []
  for j in List.range m do
    let mut c := []
    for _ in List.range (1+(seed+j)%4) do
      let mut mask := []
      for _ in List.range n do
        state := (1664525*state+1013904223)%4294967296
        mask := ((state/65536)%2==1)::mask
      state := (1664525*state+1013904223)%4294967296
      c := ((mask,false),(state/65536)%2==1)::c
    f := c::f
  return f

def hidden (n : Nat) : FormCNF :=
  [[var n 0 true,var n 1 true],[var n 0 true,xorVar n 0 1 false]]

def hiddenChain (n : Nat) : FormCNF :=
  hidden n ++ (List.range (n-1)).map (fun i => [var n i false,var n (i+1) true])

def report (name : String) (f : FormCNF) (p : Option UProblem) : IO Unit := do
  let out ← IO.getStdout
  match p with
  | none => out.putStrLn s!"{name}: {f.length} clauses -> contradiction"
  | some q =>
    out.putStrLn s!"{name}: {f.length} clauses, free={q.1.key.free}, events={q.2.length}, early={Union.early q}"
  out.flush

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut early := 0
  let mut compressed := 0
  for seed in List.range 100 do
    let n := 1+seed%6
    let f := randomForms (seed+34) n (1+seed%9)
    let rs : System := if seed%3==0 then [(mask n 0,seed%2==0)] else []
    let expected := ((words n).filter fun a => systemTest rs a && testForms f a).length
    let p := Union.prepare n rs f
    let got := Union.inferredCount n rs f
    unless got==Int.ofNat expected && Union.inferredDecision n rs f==(expected>0) do
      throw (IO.userError s!"count mismatch {seed}")
    for a in words n do
      unless Union.result p a==(systemTest rs a && testForms f a) do
        throw (IO.userError s!"pointwise mismatch {seed}")
    if expected==0 then unsat := unsat+1 else sat := sat+1
    if let some q := p then
      unless (Union.once n q.2).isNone && (Union.candidate n q.1 q.2).isNone do
        throw (IO.userError "not reduced")
      if Union.early q then early := early+1
      if q.2.length<f.length then compressed := compressed+1
  IO.println s!"random: 100 exact pointwise/count/decision, SAT={sat}, UNSAT={unsat}, early={early}, surviving event reductions={compressed}"
  for n in [3,8,16,32,64] do
    let f := hiddenChain n
    let res := Union.prepare n [] f
    report s!"hidden chain n={n}" f res
    let some p := res | throw (IO.userError "chain unexpectedly UNSAT")
    unless p.1.key.free==0 && p.2.isEmpty do
      throw (IO.userError "chain not fully inferred")
    let g := f++[[var n (n-1) false]]
    let opposed := Union.prepare n [] g
    report s!"opposed chain n={n}" g opposed
    unless opposed.isNone do
      throw (IO.userError "opposed chain unexpectedly SAT")
  let n := 100
  let pair := hidden n
  report "mixed-scope pair" pair (Union.prepare n [] pair)
  unless Union.inferredCount n [] pair==Int.ofNat (2^(n-1)) do
    throw (IO.userError "mixed-scope pair count")
  let sparse := [[var n 0 true,var n 1 true],[var n 1 false,var n 2 true],
    [var n 2 false,var n 0 false]]
  let res := Union.prepare n [] sparse
  report "three residual events" sparse res
  let some p := res | throw (IO.userError "unexpected contradiction")
  unless Union.early p && Union.inferredDecision n [] sparse do
    throw (IO.userError "union-bound SAT failed")
  IO.println "All inference tests passed."
