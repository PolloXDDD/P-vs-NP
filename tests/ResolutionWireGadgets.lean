import PvsNP.ResolutionAllocatedGates

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.GadgetTest
open ParityProjection (words value)

def support (a b : Clause) : Bool := a.all (fun l => b.contains l)

def checkTarget (f : Formula) (k : Nat) (target : Clause) : IO (List Step × Formula) := do
  let some (ss,g) := construct (localScope k target) f f |
    throw (IO.userError "local construction")
  unless run f ss==some g && g.any (fun c => support c target) do
    throw (IO.userError "missing derived subclause")
  pure (ss,g)

def checkGadget (g : WireGadget) : IO Nat := do
  for w in words g.inputs do
    let a := PvsNP.CircuitCNF.run g.inputs (value w) g.gates
    unless a g.lhs==a g.rhs do throw (IO.userError "identity")
  if g.gates.length>2 then
    IO.println s!"{g.inputs} inputs, {g.gates.length} gates: all assignments checked; general proof theorem applies"
    return 0
  let (p,_) ← checkTarget g.formula g.width (wireClause g.lhs g.rhs true)
  let (q,_) ← checkTarget g.formula g.width (wireClause g.lhs g.rhs false)
  IO.println s!"{g.inputs} inputs, {g.gates.length} gates: {p.length}+{q.length} actual local resolution steps"
  (← IO.getStdout).flush
  pure (p.length+q.length)

def source : Formula := [[⟨0,true⟩,⟨1,true⟩],[⟨0,false⟩,⟨2,true⟩]]
def stronger : Formula := [[⟨1,true⟩],[⟨0,false⟩,⟨2,true⟩]]
def resolvent : Clause := [⟨1,true⟩,⟨2,true⟩]
def sourceSteps : List Step := [⟨0,0,1⟩]

example : ∃ ss out,run stronger ss=some out ∧ Covered (source++[resolvent]) out ∧ ss.length≤1 := by
  apply run_covered (f := source) (ss := sourceSteps)
  · intro c hc
    simp [source] at hc
    rcases hc with rfl|rfl
    · refine ⟨[⟨1,true⟩],by simp [stronger],?_⟩
      intro l hl
      simp at hl
      subst l
      simp
    · exact ⟨_,by simp [stronger],fun _ hl => hl⟩
  · decide

/-- The local equality theorem tolerates nonidentity variable names
and arbitrary unrelated rows, without changing the permitted cap. -/
example : ∃ ss out,run (rename (fun i => 100+3*i) xorComm.formula++[[⟨777,true⟩]]) ss=some out ∧
    ss.length≤2*localSteps 8 4 ∧ Covered (wireEqual 106 109) out := by
  apply gadget_local_proof (g := xorComm) (r := fun i => 100+3*i) xor_comm_valid xor_comm_identity
  · intro i j hi hj eq
    change 100+3*i=100+3*j at eq
    omega
  · intro c hc
    exact ⟨c,List.mem_append_left _ hc,fun _ h => h⟩

def aliasMap (i : Nat) : Nat := if i<2 then 100 else 100*i

example : ∃ ss out,run (rename aliasMap xorComm.formula) ss=some out ∧
    ss.length≤2*localSteps 8 4 ∧ Covered (aliasEqual 200 300) out := by
  apply alias_gadget_proof (g := xorComm) (r := aliasMap) (by simp [gadgets])
  intro c hc
  exact ⟨c,hc,fun _ h => h⟩

def congruenceAlias (i : Nat) : Nat :=
  if i==2 then 0 else if i==3 then 1 else i

def congruenceDB : Formula := livePremises (rename congruenceAlias (binaryCongruence Bool.xor))

example : congruenceDB.length=8 := by decide

example : ∃ ss out,run congruenceDB ss=some out ∧
    ss.length≤2*localSteps 12 6 ∧ Covered (aliasEqual 4 5) out := by
  apply live_binary_congruence Bool.xor (r := congruenceAlias)
  intro c hc
  exact ⟨c,hc,fun _ h => h⟩

def ambientGates : List PvsNP.CircuitCNF.Gate :=
  [.constant false,xorGate 0 1,.constant true,xorGate 1 0]
def ambientMap (i : Nat) : Nat := if i==2 then 3 else if i==3 then 5 else i

theorem ambientAllocated : Allocated ambientMap 2 2 xorComm.gates ambientGates := by
  intro i g h
  cases i with
  | zero =>
    simp [xorComm] at h
    subst g
    exact ⟨1,rfl,rfl⟩
  | succ i =>
    cases i with
    | zero =>
      simp [xorComm] at h
      subst g
      exact ⟨3,rfl,rfl⟩
    | succ i => simp [xorComm] at h

example : ∃ ss out,run (PvsNP.CircuitCNF.constraints 2 ambientGates) ss=some out ∧
    ss.length≤2*localSteps 8 4 ∧ Covered (aliasEqual 3 5) out := by
  apply actual_gadget_proof (g := xorComm) (r := ambientMap) (by simp [gadgets]) ambientAllocated
  exact fun _ h => h

def main : IO Unit := do
  let mut count := 0
  let mut steps := 0
  for g in gadgets do
    let n ← checkGadget g
    count := count+1
    steps := steps+n
  let r := fun i : Nat => 100+3*i
  let f := xorComm.formula
  let target := wireClause xorComm.lhs xorComm.rhs true
  let (ps,g) ← checkTarget f xorComm.width target
  let rf := rename r f
  let mapped := ps.map (renameStep r)
  unless run rf mapped==some (rename r g) do throw (IO.userError "renamed proof")
  let db := [[⟨777,true⟩]]++rf++[[⟨1234,false⟩]]
  let some (ss,out) := embedRun rf db mapped | throw (IO.userError "ambient proof")
  unless run db ss==some out && ss.length==ps.length &&
    out.any (fun c => support c (target.map (renameLit r))) do
    throw (IO.userError "ambient proof refs")
  let (xs,_) ← checkTarget xorZeroPremises 3 (wireUnit 2 false)
  let (ys,_) ← checkTarget andZeroPremises 3 (wireUnit 2 false)
  let (zs,_) ← checkTarget complementProduct 3 (wireUnit 2 false)
  unless run stronger []==some stronger && stronger.any (fun c => support c resolvent) do
    throw (IO.userError "missing pivot reuse")
  IO.println s!"{count} gadgets; {steps} local proof instructions; ambient renaming {ss.length} instructions"
  let aliased := rename aliasMap xorComm.formula
  let aim := wireClause 200 300 true
  let scope := (List.range xorComm.width).map aliasMap
  let some (aliasSteps,aliasOut) := construct (supportScope scope aim) aliased aliased |
    throw (IO.userError "aliased consequence")
  unless run aliased aliasSteps==some aliasOut && aliasOut.any (fun c => support c aim) do
    throw (IO.userError "aliased proof")
  IO.println s!"Noninjective map: variables 0 and 1 share wire 100; {aliasSteps.length} actual proof instructions."
  let scope2 := (List.range 6).map congruenceAlias
  let aim2 := wireClause 4 5 true
  let some (liveSteps,liveOut) := construct (supportScope scope2 aim2) congruenceDB congruenceDB |
    throw (IO.userError "live congruence")
  unless run congruenceDB liveSteps==some liveOut && liveOut.any (fun c => support c aim2) do
    throw (IO.userError "live congruence output")
  IO.println s!"Aliased congruence: 4 tautological premises omitted, {liveSteps.length} actual instructions."
  IO.println s!"Zero rules: {xs.length}, {ys.length}, {zs.length} steps; missing pivot reuses a stronger row."

end PvsNP.CNF.ResolutionProof.GadgetTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.GadgetTest.main
