import PvsNP.BooleanPCSparseBarrier

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SparseBarrierTest
open Degree
open ParityProjection (value words)

def units : Formula := [[⟨0,false⟩],[⟨0,true⟩]]

example : Derivable 1 2 (polynomialInputs 1 units) (constant 1 1) := by
  apply asymmetric_merge (i := 0) (by decide : 0<1)
  · intro p hp
    have eq : p=reduce (clauseFalse 1 [⟨0,false⟩]) ∨ p=reduce (clauseFalse 1 [⟨0,true⟩]) := by
      simpa [polynomialInputs,units] using hp
    rcases eq with rfl|rfl <;> decide
  · exact .input (by decide) (by decide)
  · exact .input (by decide) (by decide)

-- A quantified exponential lower bound, not a brute-force
-- enumeration of a formula of the astronomical dimension.
example :
    ∃ f,BooleanPolynomial.Bounded (sparseFamilyDimension 10) f ∧
      (∀ c∈f,c.length=3) ∧ f.length=6*sparseFamilyDimension 10 ∧
      ¬Satisfiable f ∧ detect (sparseFamilyDimension 10) (sparseFamilyDimension 10) f=true ∧
      (∀ d ss rows,Calculus.verify (sparseFamilyDimension 10) d f ss=true →
        replay (sparseFamilyDimension 10) d f ss []=some rows → 1024≤sparseSize rows) := by
  exact width_three_parameterized_sparse_barrier (q := 10) (by decide)

def main : IO Unit := do
  let mut traceChecks := 0
  let mut sizeChecks := 0
  let mut pointChecks := 0
  let mut sampleChecks := 0
  for k in [1,2,3,4,8,16] do
    let n := 2*k+1
    let f := chain k
    let ss := chainProof k
    unless Calculus.verify n 3 f ss do throw (IO.userError "original checker")
    let some rows := replay n 3 f ss [] | throw (IO.userError "replay")
    for b in List.range 5 do
      let size := highCount b rows
      unless size≤sparseSize rows && b*size≤((List.range n).map fun i => highIncidence b i rows).sum do
        throw (IO.userError "incidence averaging")
      if b*size>0 then
        unless (List.range n).any (fun i => b*size≤n*highIncidence b i rows) do
          throw (IO.userError "no incidence choice")
      for i in List.range n do
        let r0 := restrictedRows i false rows
        let r1 := restrictedRows i true rows
        unless r0.length==rows.length && r1.length==rows.length &&
          highCount b r0+highIncidence b i rows≤size && highCount b r1≤size do
          throw (IO.userError "restriction size")
        if n≤17 && highIncidence b i rows>0 then
          unless (highVariables n b r0).length<(highVariables n b rows).length &&
            (highVariables n b r1).length<(highVariables n b rows).length do
            throw (IO.userError "high variable reduction")
        sizeChecks := sizeChecks+1
        if n≤7 && b==0 then
          for a in words n do
            for p in rows do
              unless odd (eval a (restricted i false p))==odd (eval (a.set i false) p) &&
                odd (eval a (restricted i true p))==odd (eval (a.set i true) p) do
                throw (IO.userError "restriction pointwise identity")
              pointChecks := pointChecks+2
    traceChecks := traceChecks+1
    IO.println s!"chain {k}: {n} variables, {rows.length} lines, {sparseSize rows} monomial occurrences"
    (← IO.getStdout).flush
  for n in List.range 13 do
    for k in List.range (n+1) do
      for L in List.range 15 do
        if L>0 && n≤L*k then
          unless 2*(n-k)^L≤n^L do throw (IO.userError "half-power")
          sampleChecks := sampleChecks+1
  IO.println s!"{traceChecks} numbered refutations, {sizeChecks} high-degree restriction checks"
  IO.println s!"{pointChecks} pointwise identities, {sampleChecks} integer half-power inequalities"
  IO.println s!"Explicit linear family: n = {sparseScale} * ({sparseScale} * q + 1), lower bound 2^q"

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SparseBarrierTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SparseBarrierTest.main
