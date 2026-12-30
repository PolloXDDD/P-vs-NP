import PvsNP.FastSamples
import PvsNP.SynthesisCertificate

/-! Two actually labelled inputs share their first read symbol.
They cannot be distinguished with only one transition, regardless of q.
This is a smoke test, not a resource-clock trial. -/
set_option autoImplicit false
open PvsNP PvsNP.SynthesisSamples PvsNP.SynthesisCertificate
open Std.Tactic.BVDecide.LRAT

def samples : List Sample := [⟨[true],false,1⟩,⟨[true,false,false,false,false],true,1⟩]
def instanceFormula : CNF.Formula := FastSamples.compile (q:=1) (by decide) samples

theorem smoke_unsat : ¬ CNF.Satisfiable instanceFormula := by
  intro h
  obtain ⟨p,ok⟩ := (FastSamples.compile_correct (q:=1) (by decide) _).mp h
  have a := ok ⟨[true],false,1⟩ (by simp [samples])
  have b := ok ⟨[true,false,false,false,false],true,1⟩ (by simp [samples])
  change (TrialNormal.machine (by decide : 0<1) p).eval [true] [] 1=some false at a
  change (TrialNormal.machine (by decide : 0<1) p).eval [true,false,false,false,false] [] 1=some true at b
  have eq : (TrialNormal.machine (by decide : 0<1) p).eval [true] [] 1 =
      (TrialNormal.machine (by decide : 0<1) p).eval [true,false,false,false,false] [] 1 := by
    simp only [Machine.eval,Machine.run,TrialNormal.machine]
    simp [load]
  rw [eq,b] at a
  contradiction

def main (args : List String) : IO Unit := do
  match args with
  | ["export",file] => IO.FS.writeFile file (dimacs instanceFormula)
  | ["check",file] =>
    let proof ← loadLRATProof file
    if verify instanceFormula proof then IO.println "LRAT certificate accepted"
    else throw (IO.userError "LRAT certificate rejected")
  | _ => throw (IO.userError "expected export or check")
