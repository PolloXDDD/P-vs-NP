import PvsNP.AffineTripleCover

open PvsNP PvsNP.CNF ParityProjection Affine
namespace W
export PvsNP.CNF.Affine.Union.Weighted (measured integrate entries count test witness chargedCost summary table signedState solve chargedWitness collect)
end W

def mask (n i : Nat) : Bits := (List.range n).map (· == i)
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

def hubFamily (n k : Nat) : FormCNF :=
  (List.range (2^k-1)).map fun j =>
    [((mask n 0,false),true),(((List.range n).map fun i => i>0 && (j+1).testBit (i-1),false),true)]

def independentHub (n m : Nat) : FormCNF :=
  (List.range m).map fun j => [((mask n 0,false),true),((mask n (j+1),false),true)]

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def checkHub (n k : Nat) : IO Unit := do
  let f := hubFamily n k
  let m := f.length
  let some p := Union.prepare n [] f | throw (IO.userError "missing base")
  unless p.2.length==m do throw (IO.userError s!"hub unexpectedly compressed {p.2.length}/{m}")
  let (t,cost,peak) := W.measured n (m+1) p.2
  let final := W.integrate 0 [] (t.take m)
  let cover := Frontier.scalar final
  unless cover==Int.ofNat (2^(n-1)) do
    throw (IO.userError s!"hub cover {cover}, keys {final.length}")
  unless W.entries t≤peak && cost≤m*peak do throw (IO.userError "bad width budget")
  let sums := W.collect 0 (0,0) (t.take m)
  let exactLevel := Frontier.scalar (t[m]?.getD [])==0
  let cnt := if exactLevel then some (2^p.1.key.free+sums.2-sums.1) else none
  unless cnt==some (2^(n-1)) && Union.massVerdict m (2^p.1.key.free) sums.1 sums.2 exactLevel==some true do throw (IO.userError "bad hub count")
  let some a := W.chargedWitness n p.1.key.free ⟨p,final⟩ | throw (IO.userError "missing hub witness")
  unless a.length==n && testForms f a do throw (IO.userError "bad hub witness")
  let mid := (t[m/2]?.getD []).length
  let maxRow := (t.map List.length).foldl max 0
  let wc := W.chargedCost n p.1.key.free ⟨p,final⟩
  say s!"hub n={n}, k={k}, m={m}: final table entries={W.entries t}, max row={maxRow}, middle row={mid}, peak suffix entries={peak}, intersections={cost}, final signed keys={final.length}, count={cnt}, witness requests={wc}"

def main : IO Unit := do
  let mut checks := 0
  let mut witnesses := 0
  let mut sat := 0
  let mut unsat := 0
  for seed in List.range 100 do
    let n := 2+seed%5
    let f := randomForms (seed+119) n (1+seed%8)
    let rs : System := if seed%4==0 then [(mask n 0,seed%2==0)] else []
    let expected := ((words n).filter fun a => systemTest rs a && testForms f a).length
    if expected>0 then sat := sat+1 else unsat := unsat+1
    if let some p := Union.prepare n rs f then
      for k in List.range (p.2.length+2) do
        let s := W.summary n k p.2
        let old := Union.tableSummary n k p.2
        unless s==((Union.mass old.1.1,Union.mass old.1.2),old.2) &&
          W.test n k p==Union.fastHigherTest n k p &&
          W.count n k p==Union.fastHigherCount n k p do throw (IO.userError "weighted table mismatch")
        let (t,c,b) := W.measured n (k+1) p.2
        unless (W.entries t)==W.entries (W.table n (k+1) p.2) && c≤Union.tableCost n (k+1) p.2 &&
          c≤p.2.length*b && W.entries t≤b do throw (IO.userError "weighted cost mismatch")
        let st := W.signedState n k p.2
        let (verdict,exactCount,wa) := W.solve n k p
        unless verdict==W.test n k p && exactCount==W.count n k p do throw (IO.userError "shared solve mismatch")
        if let some a := wa then
          unless a.length==n && testForms f a && systemTest rs a do throw (IO.userError "bad shared witness")
        unless Frontier.scalar st==Int.ofNat s.1.1-Int.ofNat s.1.2 do throw (IO.userError "signed mass mismatch")
        if (k%2==1 || s.2) && s.1.1<2^p.1.key.free+s.1.2 then
          let some a := W.witness n k p | throw (IO.userError "missing witness")
          unless a.length==n && testForms f a && systemTest rs a do throw (IO.userError "bad witness")
          witnesses := witnesses+1
        checks := checks+1
  say s!"random 100: SAT={sat}, UNSAT={unsat}, table checks={checks}, valid weighted witnesses={witnesses}"
  checkHub 4 3
  checkHub 5 4
  checkHub 6 5
  for m in [4,8,10] do
    let n := m+1
    let f := independentHub n m
    let some p := Union.prepare n [] f | throw (IO.userError "missing independent base")
    let (t,c,b) := W.measured n (m+1) p.2
    unless p.2.length==m && W.entries t==2^m-1 do throw (IO.userError "unexpected independent table")
    let st := W.integrate 0 [] (t.take m)
    unless Frontier.scalar st==Int.ofNat (2^m-1) && Frontier.scalar (t[m]?.getD [])==0 do
      throw (IO.userError "independent hub count")
    say s!"independent hub m={m}: keys={W.entries t}, signed keys={st.length}, intersections={c}, peak={b}, count={2^m+1}"
  say "All canonical weighted tests passed."
