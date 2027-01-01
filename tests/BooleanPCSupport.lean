import PvsNP.BooleanPCSupportAxioms

open PvsNP PvsNP.CNF BooleanPolynomial BooleanPolynomial.Calculus
open BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (words value)

/-- Independent concrete compiler used only to regression-test the
degree-preserving translation theorem. -/
def convert (source : List Step) : Option (List Step) := Id.run do
  let mut ss : List Step := []
  let mut refs : Array Nat := #[]
  for s in source do
    let fresh := ss.length
    match s with
    | .input i =>
      ss := ss++[.input i]
      refs := refs.push fresh
    | .add i j =>
      let some l := refs[i]? | return none
      let some r := refs[j]? | return none
      ss := ss++[.add l r]
      refs := refs.push fresh
    | .multiply i l =>
      let some j := refs[i]? | return none
      ss := ss++[.multiply j ⟨l.index,false⟩]
      if l.positive then
        ss := ss++[.add j fresh]
        refs := refs.push (fresh+1)
      else
        refs := refs.push fresh
  return some ss

def samplePoly (n seed : Nat) : Poly :=
  ((words n).zipIdx.filter fun e => (seed*31+e.2*17)%5<3).map
    fun (s,i) => (s,(Int.ofNat ((seed*11+i*7)%7))-3)

def main : IO Unit := do
  for k in [1,2,4,16,64,128] do
    let f := chain k
    let source := chainProof k
    let some p := convert source | throw (IO.userError "conversion failed")
    unless Calculus.verify (2*k+1) 3 f source &&
      variableVerify (2*k+1) 3 f p && p.length≤2*source.length do
      throw (IO.userError "variable-only replay failed")
    IO.println s!"chain {2*k+1} variables: {source.length} source, {p.length} variable-only steps"
  let mut evaluations := 0
  let mut topChecks := 0
  for seed in List.range 80 do
    let n := seed%4+1
    let p := samplePoly n seed
    let w := p.foldl (fun m t => max m (weight t.1)) 0
    for i in List.range n do
      for b in [false,true] do
        let q := restrictPoly i b p
        unless degreeOK n w q do throw (IO.userError "restriction degree")
        for a in words n do
          unless eval a q==eval (a.set i b) p do throw (IO.userError "restriction evaluation")
          evaluations := evaluations+1
        for s in (words n).filter (fun s => weight s==w) do
          unless (value s i || coefficient s p==coefficient s q) &&
            (odd (coefficient s p) || !(odd (coefficient s q))) do
            throw (IO.userError "new top coefficient")
          topChecks := topChecks+1
  IO.println s!"{evaluations} exact assignment evaluations, {topChecks} top-layer coefficient checks."

def tiny : Formula := [[⟨0,true⟩,⟨1,true⟩],[⟨2,false⟩,⟨3,true⟩]]

theorem tiny_bound : BooleanPolynomial.Bounded 4 tiny := by
  intro c hc l hl
  simp [tiny] at hc
  rcases hc with rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> decide

-- The second clause is the maximal relevant support of {2,3}.
theorem tiny_support : MaximalSupport tiny 2 (maskVariables (hyperKey 4 (clauseAt tiny 1))) [1] := by
  have vars : maskVariables (hyperKey 4 (clauseAt tiny 1))=[2,3] := by decide
  rw [vars]
  refine ⟨⟨⟨by simp,by simp [tiny],by simp⟩,?_⟩,?_⟩
  · intro x h
    obtain ⟨j,hj,occ,_⟩ := h
    have je : j=1 := by simpa using hj
    subst j
    obtain ⟨l,hl,rfl⟩ := occ
    simp [clauseAt,tiny] at hl
    rcases hl with rfl|rfl <;> simp
  · intro t tr j hj
    have jl := tr.1.2.1 j hj
    change j<2 at jl
    by_cases je : j=1
    · simp [je]
    · have jz : j=0 := by omega
      subst j
      have b : BoundaryVar tiny t 0 := by
        refine ⟨0,hj,⟨⟨0,true⟩,by simp [clauseAt,tiny],rfl⟩,?_⟩
        intro i hi occ
        have lt := tr.1.2.1 i hi
        change i<2 at lt
        by_cases ie : i=0
        · exact ie
        · have ie' : i=1 := by omega
          subst i
          obtain ⟨l,hl,e⟩ := occ
          simp [clauseAt,tiny] at hl
          rcases hl with rfl|rfl <;> simp at e
      have impossible := tr.2 0 b
      simp at impossible

-- Instantiate the reduction theorem on actual clause positions.
example (p : Poly)
    (cap : degreeOK 4 (weight (hyperKey 4 (clauseAt tiny 1))) p=true)
    (h : Ideal 4 (selectedFormula tiny [0,1]) p) :
    ∃ q : Poly,degreeOK 4 (weight (hyperKey 4 (clauseAt tiny 1))) q=true ∧
      coefficient (hyperKey 4 (clauseAt tiny 1)) q=coefficient (hyperKey 4 (clauseAt tiny 1)) p ∧
      Ideal 4 (selectedFormula tiny [1]) q ∧
      TopZeros (weight (hyperKey 4 (clauseAt tiny 1))) p q :=
  support_ideal_reduce tiny_bound (by decide) tiny_support
    (by simp [SmallSet,tiny] : SmallSet tiny 2 [0,1]) (by simp) cap h
