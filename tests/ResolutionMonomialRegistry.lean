import PvsNP.ResolutionMaskFactors

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.MonomialRegistryTest
open PvsNP.CircuitCNF (constraints WellFormed)
open ParityProjection (words value)
open DecisionDiagram.Branching.CoverTable (union)

def m1 : MonomialPlan := ⟨2,[0,1],[]⟩
def m2 : MonomialPlan := ⟨5,[1,0,0],[[0,1,0],[0,0,1],[0,1]]⟩

def registry := [m1,m2]
def source := [m1,m2]
def reps := [m1,m1]
def originalSum := factorBlock true 20 (monomialOutputs source)
def emptySum := factorBlock true 23 []
def originalGates := m1.gates++(m2.gates++(originalSum++emptySum))
def originalDB := constraints 2 m1.gates++
  (constraints 5 m2.gates++(constraints 20 originalSum++constraints 23 emptySum))

theorem db_matches : originalDB=constraints 2 originalGates := by
  unfold originalDB originalGates
  rw [ExtendedResolution.constraints_append]
  change _ = constraints 2 m1.gates++constraints 5 (m2.gates++(originalSum++emptySum))
  rw [ExtendedResolution.constraints_append]
  change _ = constraints 2 m1.gates++(constraints 5 m2.gates++constraints 20 (originalSum++emptySum))
  rw [ExtendedResolution.constraints_append]
  rfl

theorem m1_valid : m1.Valid originalDB 3 := by
  refine ⟨by decide,rfl,by decide,?_⟩
  intro c hc
  exact List.mem_append_left _ hc

theorem m2_valid : m2.Valid originalDB 3 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · exact ⟨FactorMove.exchange [] [0] 1 0,
      ⟨FactorMove.exchange [0] [] 1 0,⟨FactorMove.duplicate [] [1] 0 rfl,rfl⟩⟩⟩
  · intro c hc
    exact List.mem_append_right _ (List.mem_append_left _ hc)

theorem reg_valid : ∀ m∈registry,m.Valid originalDB 3 := by
  intro m hm
  change m∈[m1,m2] at hm
  rcases List.mem_cons.mp hm with rfl|hm
  · exact m1_valid
  · have e : m=m2 := by simpa using hm
    subst m
    exact m2_valid

theorem source_rows : BlockRows originalDB true 20 (monomialOutputs source) := by
  apply block_rows
  intro c hc
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))

theorem empty_rows : BlockRows originalDB true 23 [] := by
  apply block_rows
  intro c hc
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hc))

/-- Two monomials with distinct numeric output wires have the same
support and a genuine numbered equality proof. -/
example : EqProof originalDB 4 8 (compareCost 3 3) :=
  MonomialPlan.compare m1_valid m2_valid rfl

example : representative registry m1 = representative registry m2 :=
  representative_same (by simp [registry]) rfl

example : registryWord registry source=[4,4] := rfl

/-- The registry automatically maps both terms to the same earlier
wire. The augmented proof shows the original XOR equals the empty
XOR, without any extra assumptions on the two variables. -/
example : ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed 24 gs ∧
    gs.length≤wordGateBound 2+wordGateBound 0 ∧
    EqProof (originalDB++constraints 24 gs) 22 23 (polynomialCompareCost 3 2 0) := by
  apply allocate_registry_comparison (ms := registry) (xs := source) (ys := [])
    (u := 20) (v := 23) (L := 3) reg_valid
  · intro m hm
    exact hm
  · simp
  · intro m hm
    change m∈[m1,m2] at hm
    rcases List.mem_cons.mp hm with rfl|hm
    · decide
    · have e : m=m2 := by simpa using hm
      subst m
      decide
  · exact source_rows
  · exact empty_rows
  · rfl

def zeroStates : List (List Nat) := [[]]
def zeroGates := planGates true 24 (monomialOutputs reps::zeroStates)
def zeroDB := originalDB++constraints 24 zeroGates

theorem zero_plan : MovePlan true (monomialOutputs reps) zeroStates [] :=
  ⟨FactorMove.cancel [] [] 4 rfl,rfl⟩

example : PinProof zeroDB 22 false
    (replaceCost (compareCost 3 3) 2+normalizeCost 2+transCost+localSteps 3 2) := by
  apply monomial_replacement_zero (L := 3) (u := 20) (v := 24) (xs := source)
    (reps := reps) (states := zeroStates)
  · exact representative_pairs (fun m hm => monomial_valid_extend (reg_valid m hm)
      (fun c hc => List.mem_append_left _ hc)) (xs := source) (fun _ hm => hm)
  · exact block_rows_extend source_rows (fun c hc => List.mem_append_left _ hc)
  · exact zero_plan
  · decide
  · rfl
  · intro c hc
    exact List.mem_append_right _ hc

def main : IO Unit := do
  unless originalGates.length==22 && zeroGates.length==4 do
    throw (IO.userError "allocation size")
  unless registryWord registry source==[4,4] &&
      registryWord [m2,m1] source==[8,8] do
    throw (IO.userError "registry representatives")
  for a in words 2 do
    let out := PvsNP.CircuitCNF.run 2 (value a) (originalGates++zeroGates)
    unless out 4==(value a 0 && value a 1) && out 4==out 8 &&
      !out 22 && !out 23 && !out 26 && !out 27 do
      throw (IO.userError "independent monomial cancellation")
  let mut maskCases := 0
  for x in words 4 do
    for y in words 4 do
      unless normalizeFactors false (maskFactors 3 x++maskFactors 3 y)==maskFactors 3 (union x y) &&
        (maskFactors 3 x==maskFactors 3 y)==(x==y) do
        throw (IO.userError "mask support comparison")
      maskCases := maskCases+1
  IO.println s!"{maskCases} mask-pair tests: exact support union and injectivity at fixed width."
  IO.println "Kernel-checked distinct monomial equality, registry comparison to empty XOR, and zero unit proof."
  IO.println "26 actual gates, 4 assignments; both registry orders select a single common representative."

end PvsNP.CNF.ResolutionProof.MonomialRegistryTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.MonomialRegistryTest.main
