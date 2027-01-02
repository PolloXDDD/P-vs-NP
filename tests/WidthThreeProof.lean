import PvsNP.WidthThreeEquivalence

set_option autoImplicit false
namespace PvsNP.CNF.WidthThree.Test
open ResolutionProof
open PvsNP.CircuitCNF (constraints)

def posSlots : Slots := [some ⟨0,true⟩,none]
def negSlots : Slots := [some ⟨0,false⟩,none]
def repeated : Slots := [some ⟨0,true⟩,none,some ⟨0,true⟩,some ⟨1,false⟩]
def taut : Slots := [some ⟨0,true⟩,some ⟨0,false⟩,none]

def dbFor (a : Nat) (ls : Slots) : Formula :=
  [ls.filterMap id]++constraints a (blockGates a ls)

theorem named (a : Nat) (ls : Slots) (bd : ∀ l∈ls.filterMap id,l.index<a) :
    ∃ ss out,run (dbFor a ls) ss=some out ∧
      ss.length≤4*ls.length ∧ WirePin out (a+ls.length) true :=
  block_pin bd (singleton_covered (by simp [dbFor])) (fun p hp => List.mem_append_right _ hp)

example := named 1 posSlots (by intro l hl; simp [posSlots] at hl; subst l; decide)
example := named 1 negSlots (by intro l hl; simp [negSlots] at hl; subst l; decide)
example := named 2 repeated (by intro l hl; simp [repeated] at hl; rcases hl with rfl|rfl <;> decide)
example := named 1 taut (by intro l hl; simp [taut] at hl; rcases hl with rfl|rfl <;> decide)
example := named 0 [] (by simp)
example := named 0 [none,none] (by simp)

-- Real three-step numbered traces: the active OR implication is
-- derived by resolving on its preceding accumulator. Then the
-- original literal and the inactive identity are consumed.
def posSteps : List Step := [⟨1,3,5⟩,⟨0,0,8⟩,⟨2,9,7⟩]
def negSteps : List Step := [⟨1,2,4⟩,⟨0,8,0⟩,⟨2,9,7⟩]

def pinCheck (a : Nat) (ls : Slots) (ss : List Step) : Bool :=
  match run (dbFor a ls) ss with
  | none => false
  | some out => out.any fun c => c.all fun l => l==⟨a+ls.length,true⟩

example : pinCheck 1 posSlots posSteps=true := by decide
example : pinCheck 1 negSlots negSteps=true := by decide
example : pinCheck 1 posSlots [⟨1,3,8⟩]=false := by decide

-- A real width-reduced source refutation, using its original
-- clause indices and no added source gates.
def base : Formula := [[]]
def F := reducedFormula base
def sourceWord := ExtendedResolution.encode ⟨[],[⟨1,4,0⟩,⟨2,8,9⟩]⟩

theorem source_checked : ExtendedResolution.verifyWord F sourceWord=true := by decide

example : ∃ target,ExtendedResolution.verifyWord base target=true ∧
    target.length≤resolutionWordCost (formulaCode base).length base.length
      ((formulaCode F).length+sourceWord.length)
      (4*(formulaCode base).length*base.length+sourceWord.length) :=
  transport_word_structural source_checked

-- Nonempty contradictory source clauses exercise both OR polarities
-- in the *canonical* reduction. Work backward through identity
-- slots, then use the actual false initial accumulator.
def opposed : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def opposedF := reducedFormula opposed
def opposedN := (formulaCode opposed).length
def opposedBlock := 4*(opposedN+1)+1

def fixtureBlock (j : Nat) (positive : Bool) (start : Nat) : List Step :=
  let n := opposedN
  let a := n+j*(n+1)
  let off := j*opposedBlock
  let last := off+opposedBlock-1
  let identities := (List.range (n-1)).map fun k =>
    ⟨a+n-k,if k=0 then last else start+k-1,off+4*(n-k)⟩
  identities++[⟨a+1,start+n-2,off+4+(if positive then 0 else 1)⟩,
    ⟨a,start+n-1,off⟩]

def opposedSteps : List Step :=
  let start := opposedF.length
  let pos := fixtureBlock 0 true start
  let neg := fixtureBlock 1 false (start+pos.length)
  pos++neg++[⟨0,start+pos.length-1,start+pos.length+neg.length-1⟩]

def opposedWord := ExtendedResolution.encode ⟨[],opposedSteps⟩

set_option maxRecDepth 10000 in
theorem opposed_checked : ExtendedResolution.verifyWord opposedF opposedWord=true := by
  unfold opposedWord ExtendedResolution.verifyWord
  rw [ExtendedResolution.roundtrip]
  apply ExtendedResolution.verify_exact.mpr
  exact ⟨rfl,by change ResolutionProof.verify opposedF opposedSteps=true; decide⟩

example : ExtendedResolution.Trace.ExtendedPolynomialBounded ↔
    ExtendedPC.WidthThreePolynomialBounded ExtendedPC.verifyWord :=
  arbitrary_extended_degree_three_bounded_iff

def main : IO Unit := do
  unless pinCheck 1 posSlots posSteps && pinCheck 1 negSlots negSteps do
    throw (IO.userError "numbered guarded trace")
  if pinCheck 1 posSlots [⟨1,3,8⟩] then
    throw (IO.userError "accepted forward reference")
  unless ExtendedResolution.verifyWord F sourceWord do
    throw (IO.userError "width-three source proof")
  IO.println s!"Six slot shapes kernel-checked; two explicit three-step signed guard traces, invalid forward reference rejected."
  unless ExtendedResolution.verifyWord opposedF opposedWord do
    throw (IO.userError "opposite units source proof")
  IO.println s!"Opposite units: {opposedSteps.length} actual width-three source steps, {opposedWord.length} proof bits, checked."
  IO.println s!"Actual width-reduced source word: {sourceWord.length} bits, checked; structural transport and both boundedness equivalences kernel-checked."

end PvsNP.CNF.WidthThree.Test

def main : IO Unit := PvsNP.CNF.WidthThree.Test.main
