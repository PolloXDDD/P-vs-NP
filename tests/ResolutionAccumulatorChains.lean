import PvsNP.ResolutionFactorPlan

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.AccumulatorTest
open PvsNP.CircuitCNF (constraints Gate)
open ParityProjection (words value)

def exchangeGates : List PvsNP.CircuitCNF.Gate :=
  [xorGate 0 1,xorGate 4 2,xorGate 5 3,xorGate 0 1,
   xorGate 7 3,xorGate 8 2,xorGate 6 1,xorGate 9 1]
def exchangeDB : Formula := constraints 4 exchangeGates

theorem exchange_row {j : Nat} {g : PvsNP.CircuitCNF.Gate}
    (h : exchangeGates[j]?=some g) : GateRows exchangeDB (4+j) g :=
  actual_gate_rows h (fun _ h => h)

example : ∃ ss out,run exchangeDB ss=some out ∧
    ss.length≤binaryRuleCost+(exchangeCost+binaryRuleCost) ∧ WireEq out 10 11 := by
  have a : GateRows exchangeDB 4 (xorGate 0 1) := exchange_row (j := 0) rfl
  have b : GateRows exchangeDB 7 (xorGate 0 1) := exchange_row (j := 3) rfl
  have p : GateRows exchangeDB 5 (xorGate 4 2) := exchange_row (j := 1) rfl
  have z : GateRows exchangeDB 6 (xorGate 5 3) := exchange_row (j := 2) rfl
  have q : GateRows exchangeDB 8 (xorGate 7 3) := exchange_row (j := 4) rfl
  have w : GateRows exchangeDB 9 (xorGate 8 2) := exchange_row (j := 5) rfl
  have l : GateRows exchangeDB 10 (xorGate 6 1) := exchange_row (j := 6) rfl
  have r : GateRows exchangeDB 11 (xorGate 9 1) := exchange_row (j := 7) rfl
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one,chainEnd] using whole_exchange (as := [(1,4)]) (bs := [(1,7)]) (xs := [(1,10)]) (ys := [(1,11)])
    xor_exchange (eq_refl _ 0) ⟨a,trivial⟩ ⟨b,trivial⟩ ⟨eq_refl _ 1,trivial⟩
    p z q w ⟨l,trivial⟩ ⟨r,trivial⟩ ⟨eq_refl _ 1,trivial⟩

def cancelGates : List PvsNP.CircuitCNF.Gate := [xorGate 0 1,xorGate 2 1]
def cancelDB : Formula := constraints 2 cancelGates

example : ∃ ss out,run cancelDB ss=some out ∧ ss.length≤cancelCost ∧ WireEq out 3 0 := by
  have a : GateRows cancelDB 2 (xorGate 0 1) := actual_gate_rows (j := 0) (gs := cancelGates) rfl (fun _ h => h)
  have b : GateRows cancelDB 3 (xorGate 2 1) := actual_gate_rows (j := 1) (gs := cancelGates) rfl (fun _ h => h)
  exact compose_cancel (eq_refl _ 0) a b

def duplicateGates : List PvsNP.CircuitCNF.Gate := [andGate 0 1,andGate 2 1]
def duplicateDB : Formula := constraints 2 duplicateGates

example : ∃ ss out,run duplicateDB ss=some out ∧ ss.length≤duplicateCost ∧ WireEq out 3 2 := by
  have a : GateRows duplicateDB 2 (andGate 0 1) :=
    actual_gate_rows (j := 0) (gs := duplicateGates) rfl (fun _ h => h)
  have b : GateRows duplicateDB 3 (andGate 2 1) :=
    actual_gate_rows (j := 1) (gs := duplicateGates) rfl (fun _ h => h)
  exact compose_duplicate (eq_refl _ 0) a b a

def checkChain (op : Bool→Bool→Bool) (start : Nat) (xs : List Nat) (a : Nat→Bool) : Bool :=
  let out := PvsNP.CircuitCNF.run (start+1) a (chainGates op start xs)
  out (chainEnd start (namedChain start xs))==xs.foldl (fun b i => op b (a i)) (a start)

def samplePlan : List (List Nat) := [[1,2,2],[1]]

example : MovePlan true [2,1,2] samplePlan [1] := by
  exact ⟨FactorMove.exchange [] [2] 2 1,⟨FactorMove.cancel [1] [] 2 rfl,rfl⟩⟩

example : ∃ states,MovePlan true [2,1,2] states (normalizeFactors true [2,1,2]) ∧
    states.length≤3^2+3 ∧ PvsNP.CircuitCNF.WellFormed 3 (planGates true 3 ([2,1,2]::states)) ∧
    (planGates true 3 ([2,1,2]::states)).length≤(1+3)*(3^2+3+1) := by
  apply allocated_normalization_plan
  intro a ha
  simp at ha
  rcases ha with rfl|rfl|rfl <;> decide

def main : IO Unit := do
  let mut cases := 0
  for n in List.range 9 do
    let xs := List.replicate n 0++[1,0,1]
    for a in words 3 do
      unless checkChain Bool.xor 2 xs (value a) && checkChain (· && ·) 2 xs (value a) do
        throw (IO.userError "named accumulator execution")
      cases := cases+2
  for a in words 4 do
    let full := PvsNP.CircuitCNF.run 4 (value a) exchangeGates
    unless full 10==full 11 do throw (IO.userError "whole exchange")
  for a in words 2 do
    let c := PvsNP.CircuitCNF.run 2 (value a) cancelGates
    let d := PvsNP.CircuitCNF.run 2 (value a) duplicateGates
    unless c 3==c 0 && d 3==d 2 do throw (IO.userError "duplicate/cancel")
  -- Replay the existing exact local derivation for the small cancellation
  -- gadget independently of the kernel-instantiated chain theorem.
  let target := wireClause 3 0 true
  let some (ss,out) := construct (localScope 4 target) cancelDB cancelDB |
    throw (IO.userError "local cancel construction")
  unless run cancelDB ss==some out && out.any (fun c => c.all (fun l => target.contains l)) do
    throw (IO.userError "local cancellation replay")
  let mut normalCases := 0
  for w in words 6 do
    let xs := w.map (fun b => if b then 2 else 1)++[0,2,0,1]
    for p in [false,true] do
      let normal := normalizeFactors p xs
      for a in words 3 do
        unless evaluateFactors p (value a) false xs==evaluateFactors p (value a) false normal &&
            evaluateFactors p (value a) true xs==evaluateFactors p (value a) true normal do
          throw (IO.userError "normalization semantics")
        normalCases := normalCases+1
  unless normalizeFactors true [2,1,2,0,1,2]==[0,2] &&
      normalizeFactors false [2,1,2,0,1,2]==[0,1,2] do
    throw (IO.userError "normalized canonical outputs")
  let blocks := planGates true 3 ([2,1,2]::samplePlan)
  unless blocks.length==10 do throw (IO.userError "plan gate count")
  for a in words 3 do
    let full := PvsNP.CircuitCNF.run 3 (value a) blocks
    unless full 6==full 10 && full 10==full 12 && full 12==value a 1 do
      throw (IO.userError "allocated normalization plan")
  IO.println "Allocated sample normalization: 10 actual gates, three equal outputs across eight assignments."
  IO.println s!"{normalCases} normalization assignment checks; sorted parity and idempotent examples."
  IO.println s!"{cases} named accumulator assignments, 16 internal exchange and 8 cancellation/duplicate assignments."
  IO.println s!"Actual local cancellation proof: {ss.length} numbered steps; full-prefix/suffix and aliased duplicate kernel instances checked."

end PvsNP.CNF.ResolutionProof.AccumulatorTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.AccumulatorTest.main
