import PvsNP.SynthesisCertificate

/-! End-to-end DIMACS/LRAT smoke test. Zero clock is intentionally
impossible; this is not a finite SAT trial at the prescribed resource clock. -/
set_option autoImplicit false
open PvsNP PvsNP.SynthesisCertificate PvsNP.SynthesisSamples
open Std.Tactic.BVDecide.LRAT

def tiny : CNF.Formula := [[⟨0,true⟩],[⟨0,false⟩]]
#guard verify tiny #[.addEmpty 3 #[1,2]]
#guard !verify tiny #[]

def sample : CNF.Formula := compile (q:=1) (by decide) [⟨[],true,0⟩]

/-- Independent kernel proof of the smoke instance, without native evaluation. -/
theorem smoke_unsat : ¬ CNF.Satisfiable sample := by
  intro h
  obtain ⟨p,passes⟩ := (compile_correct (q:=1) (by decide) _).mp h
  have bad := passes ⟨[],true,0⟩ (by simp)
  change none=some true at bad
  contradiction

def main (args : List String) : IO Unit := do
  match args with
  | ["export",file] => IO.FS.writeFile file (dimacs sample)
  | ["check",file] =>
    let proof ← loadLRATProof file
    if verify sample proof then IO.println "LRAT certificate accepted"
    else throw (IO.userError "LRAT certificate rejected")
  | _ => throw (IO.userError "expected export or check")
