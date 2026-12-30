import PvsNP.FastLabels

/-! Export the exact finite trial labels for external witness search.
    A proposed witness must still be independently checked in Lean. -/
open PvsNP PvsNP.SynthesisSamples

def main (args : List String) : IO Unit := do
  match args with
  | [states,horizon] =>
    let some q := states.toNat? | throw (IO.userError "invalid state count")
    let some t := horizon.toNat? | throw (IO.userError "invalid horizon")
    for s in CNF.fastSamples q t do
      let word := String.ofList (s.word.map fun b => if b then '1' else '0')
      IO.println s!"{word} {if s.label then 1 else 0} {s.time}"
  | _ => throw (IO.userError "expected states horizon")
