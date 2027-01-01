import PvsNP.ResolutionMonomialAppend

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.DistributionTest
open PvsNP.CircuitCNF (constraints WellFormed)
open ParityProjection (words value)
open BooleanPolynomial (variableMask)
open DecisionDiagram.Branching.CoverTable (union)

def xs : List Nat := [0,1,0]
def oldGates := factorBlock true 3 xs
def oldDB := constraints 3 oldGates++[wireUnit 6 false]
def gates := distGates 7 2 3 xs
def ext := oldDB++constraints 7 gates

theorem oldRows : BlockRows oldDB true 3 xs :=
  block_rows (fun _ hc => List.mem_append_left _ hc)

theorem oldZero : WirePin oldDB 6 false := by
  intro c hc
  have eq : c=wireUnit 6 false := by simpa using hc
  subst c
  exact ⟨_,List.mem_append_right _ (by simp),fun _ h => h⟩

example : WellFormed 7 gates ∧ gates.length=11 ∧ distributedOutput 7 3 xs+1=7+gates.length ∧
    PinProof ext 17 false (distZeroCost 3) := by
  exact allocated_distribution_zero (x := 2) oldRows oldZero (by decide) (by decide)
    (by intro b hb; simp [xs] at hb; rcases hb with rfl|rfl|rfl <;> decide)

example : ProductPairs ext 2 xs [9,12,15] := by
  exact dist_allocated_factor_pairs (chain_rows_extend oldRows.2
    (fun c hc => List.mem_append_left _ hc)) (fun c hc => List.mem_append_right _ hc)

def copyGates := factorBlock true 18 [9,12,15]
def copyDB := ext++constraints 18 copyGates

example : EqProof copyDB 17 21 (replaceCost 0 3) := by
  apply distributed_block_compare (fresh := 7) (x := 2) (a := 3) (xs := xs)
    (v := 18) (ys := [9,12,15])
  · exact chain_rows_extend oldRows.2 (fun c hc => List.mem_append_left _ (List.mem_append_left _ hc))
  · intro c hc
    exact List.mem_append_left _ (List.mem_append_right _ hc)
  · exact block_rows (fun c hc => List.mem_append_right _ hc)
  · exact ⟨eq_proof_refl _ _,eq_proof_refl _ _,eq_proof_refl _ _,trivial⟩

def emptyDB : Formula := constraints 1 (factorBlock true 1 [])
theorem emptyRows : BlockRows emptyDB true 1 [] := block_rows (fun _ hc => hc)

example : PinProof (emptyDB++constraints 2 (distGates 2 0 1 []))
    3 false (distZeroCost 0) := by
  exact (allocated_distribution_zero emptyRows emptyRows.1 (fresh := 2) (x := 0)
    (by decide) (by decide) (by simp)).2.2.2

def m : MonomialPlan := ⟨2,[1,0],[[0,1]]⟩
def n : MonomialPlan := ⟨9,[1,0,0],[[0,1,0],[0,0,1],[0,1]]⟩
def target : MonomialPlan := ⟨24,[0,1],[]⟩
def mulGates := m.gates++([andGate 4 0]++(n.gates++target.gates))
def mulDB := constraints 2 m.gates++(constraints 8 [andGate 4 0]++
  (constraints 9 n.gates++constraints 24 target.gates))

theorem mValid : m.Valid mulDB 3 := by
  refine ⟨by decide,⟨FactorMove.exchange [] [] 1 0,rfl⟩,by decide,?_⟩
  intro c hc
  exact List.mem_append_left _ hc

theorem nValid : n.Valid mulDB 3 := by
  refine ⟨by decide,⟨FactorMove.exchange [] [0] 1 0,
    ⟨FactorMove.exchange [0] [] 1 0,⟨FactorMove.duplicate [] [1] 0 rfl,rfl⟩⟩⟩,by decide,?_⟩
  intro c hc
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))

theorem targetValid : target.Valid mulDB 3 := by
  refine ⟨by decide,rfl,by decide,?_⟩
  intro c hc
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hc))

theorem productGate : GateRows mulDB 8 (andGate 4 0) :=
  actual_gate_rows (n := 8) (j := 0) (gs := [andGate 4 0]) rfl
    (fun _ hc => List.mem_append_right _ (List.mem_append_left _ hc))

example : EqProof mulDB 8 26 (appendFactorCost 3+compareCost 3 3+transCost) :=
  product_monomial_compare mValid nValid rfl productGate targetValid rfl

example : normalizeFactors false ([1,0]++[0])=
    maskFactors 0 (union [true,true] (variableMask 2 0)) :=
  appended_support_union (n := 2) (by decide) (by decide) rfl

def main : IO Unit := do
  unless gates.length==11 && distributedFactors 7 3 xs==[9,12,15] &&
      distributedOutput 7 3 xs==17 && mulGates.length==25 do
    throw (IO.userError "allocated products")
  let mut models := 0
  for a in words 3 do
    let out := PvsNP.CircuitCNF.run 3 (value a) (oldGates++gates++copyGates)
    unless out 17==(out 6 && value a 2) && out 9==(value a 0 && value a 2) &&
        out 12==(value a 1 && value a 2) && out 9==out 15 &&
        out 17==out 21 do throw (IO.userError "distributed XOR")
    if !out 6 then
      models := models+1
      unless !out 17 do throw (IO.userError "distribution zero")
  unless models==4 do throw (IO.userError "old zero unit models")
  for a in words 2 do
    let out := PvsNP.CircuitCNF.run 2 (value a) mulGates
    unless out 8==out 26 && out 8==(value a 0 && value a 1) do
      throw (IO.userError "appended monomial product")
  let mut cases := 0
  for mask in words 4 do
    for i in List.range 4 do
      unless normalizeFactors false (maskFactors 0 mask++[i])==
          maskFactors 0 (union mask (variableMask 4 i)) do
        throw (IO.userError "mask union")
      cases := cases+1
  IO.println "Kernel-checked actual distributed zero, product-factor rows, noncontiguous chain comparison, empty chain and appended monomial proof."
  IO.println s!"11 fresh distribution gates, 8 assignments (4 old-zero models), 25 monomial gates on 4 assignments, {cases} variable-mask union cases."

end PvsNP.CNF.ResolutionProof.DistributionTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.DistributionTest.main
