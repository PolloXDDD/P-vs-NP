import PvsNP.OrbitSearch
import PvsNP.FirstTrial.Exact

/-! Executable tests of the orbit-reduced demand-driven search. -/
open PvsNP PvsNP.SynthesisSamples PvsNP.ControlSymmetry

def sample (r : Nat) (x : Bits) : Sample :=
  ⟨x,CNF.fastLabel x,(budget r).atSize x.length⟩

def parseWord (s : String) : Option Bits :=
  s.toList.mapM fun c => if c='0' then some false else if c='1' then some true else none

def main (args : List String) : IO Unit := do
  match args with
  | ["first"] =>
    IO.println (orbitSolve (by decide : 0<1) (FirstTrial.samples.map (sample 1)))
  | ["all",states,horizon] =>
    let some q := states.toNat? | throw (IO.userError "invalid state count")
    let some t := horizon.toNat? | throw (IO.userError "invalid horizon")
    if h : 0<q then IO.println (orbitSolve h (CNF.fastSamples q t))
    else throw (IO.userError "state count must be positive")
  | "words"::states::ws =>
    let some q := states.toNat? | throw (IO.userError "invalid state count")
    let some words := ws.mapM parseWord | throw (IO.userError "invalid binary word")
    if h : 0<q then IO.println (orbitSolve h (words.map (sample q)))
    else throw (IO.userError "state count must be positive")
  | _ => throw (IO.userError "expected first, all states horizon, or words states words...")
