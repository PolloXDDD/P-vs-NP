import PvsNP.GroupedSamples
import PvsNP.SynthesisCertificate

/-! A CLI for small sample sets at the actual resource clock. -/
set_option autoImplicit false
open PvsNP PvsNP.SynthesisSamples PvsNP.SynthesisCertificate
open Std.Tactic.BVDecide.LRAT

def parseWord (s : String) : Option Bits :=
  s.toList.mapM fun c => if c='0' then some false else if c='1' then some true else none

def build (q : Nat) (words : List Bits) : CNF.Formula :=
  if h : 0<q then GroupedSamples.compile h (words.map (labelled q)) else []

def extract (q : Nat) (model : String) : List Nat :=
  let positives := ((model.splitOn "\n").filter fun l => l.startsWith "v ").flatMap fun l =>
    ((l.splitOn " ").filterMap String.toNat?)
  (List.range (9*q)).map fun e =>
    match (List.range (SynthesisTable.actionCount q)).filter (fun i =>
      positives.contains (1+e*SynthesisTable.actionCount q+i)) with
    | [i] => i
    | _ => SynthesisTable.actionCount q

def evaluateModel (q horizon : Nat) (model : String) : IO Unit := do
  if h : 0<q then
    unless (model.splitOn "\n").contains "s SATISFIABLE" do
      throw (IO.userError "solver did not report SAT")
    let actions := extract q model
    if actions.any (fun i => i≥SynthesisTable.actionCount q) then
      throw (IO.userError "incomplete model table")
    IO.println s!"table={actions}"
    let t : SynthesisTable.Table q := fun s x d =>
      let i := actions[SynthesisTable.entry s x d]?.getD 0
      ⟨i % SynthesisTable.actionCount q, Nat.mod_lt _ (by unfold SynthesisTable.actionCount; omega)⟩
    let p := SynthesisTable.program t
    let ss := allSamples q horizon
    let failures := ss.filter fun s => (TrialNormal.machine h p).eval s.word [] s.time != some s.label
    IO.println s!"tested {ss.length} words through length {horizon}; failures={failures.length}"
    for s in failures.take 5 do
      IO.println s!"counterexample {s.word}, expected {s.label}, clock={s.time}, got {(TrialNormal.machine h p).eval s.word [] s.time}"
  else throw (IO.userError "state count must be positive")

def main (args : List String) : IO Unit := do
  match args with
  | ["candidate",states,file,horizon] =>
    let some q := states.toNat? | throw (IO.userError "invalid state count")
    let some t := horizon.toNat? | throw (IO.userError "invalid horizon")
    evaluateModel q t (← IO.FS.readFile file)
  | cmd :: states :: file :: ws =>
    let some q := states.toNat? | throw (IO.userError "invalid state count")
    if q=0 then throw (IO.userError "state count must be positive")
    let some words := ws.mapM parseWord | throw (IO.userError "invalid binary word")
    if words.any (fun x => x.length≤q) then throw (IO.userError "word too short for trial")
    let samples := words.map (labelled q)
    for s in samples do IO.println s!"{s.word} -> {s.label}, clock={s.time}"
    let short := cmd.startsWith "short:"
    let cap := (cmd.drop 6).toString.toNat?.getD 0
    let f := if short then
      if h : 0<q then GroupedSamples.compile h (samples.map fun s => {s with time := min cap s.time})
      else []
      else build q words
    if cmd="export" || short then
      if short then IO.println s!"short clock cap={cap}; UNSAT is not a resource-level proof"
      IO.println s!"clauses={f.length}"
      IO.FS.writeFile file (dimacs f)
    else if cmd="check" then
      let proof ← loadLRATProof file
      if verify f proof then IO.println "LRAT certificate accepted"
      else throw (IO.userError "LRAT certificate rejected")
    else throw (IO.userError "expected export or check")
  | _ => throw (IO.userError "expected export/check states file words...")
