import PvsNP.BooleanPCCompressedGap

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.EncodedSizeTest
open Degree
open ParityProjection (words)

def units : Formula := [[⟨0,false⟩],[⟨0,true⟩]]
def unitSteps : List Step := [.input 0,.input 1,.add 0 1]

example : Calculus.verify 1 1 units unitSteps=true := by decide

-- The actual replay can be transported to an arbitrary larger width
-- and back to the original width, with no increase in sparse size.
example :
    ∃ rows, replay 1 1 units unitSteps []=some rows ∧
      RefutingTrace 7 7 (polynomialInputs 7 units) (resizeRows 7 rows) ∧
      sparseSize (resizeRows 7 rows)≤sparseSize rows := by
  obtain ⟨rows,run,trace⟩ := checked_refuting_trace (n := 1) (d := 1) (f := units) (ss := unitSteps) (by decide)
  have b1 : BooleanPolynomial.Bounded 1 units := by
    intro c hc l hl
    simp [units] at hc
    rcases hc with rfl|rfl <;> simp at hl <;> subst l <;> decide
  have b7 : BooleanPolynomial.Bounded 7 units := fun c hc l hl => Nat.lt_trans (b1 c hc l hl) (by decide)
  exact ⟨rows,run,trace.resize b1 b7,resize_size_le 7 rows⟩

-- A theorem instance with the exact unary encoding and arbitrary
-- ambient proof dimensions. No astronomical formula is enumerated.
example : ∃ f, ¬Satisfiable f ∧ ¬LanguageOfCNF (formulaCode f) ∧
    (∀ m d ss rows,Calculus.verify m d f ss=true → replay m d f ss []=some rows →
      10*((formulaCode f).length+1)^3<sparseSize rows) :=
  numbered_sparse_no_polynomial 10 3

def main : IO Unit := do
  let mut pointChecks := 0
  let mut termChecks := 0
  let mut proofChecks := 0
  for m in List.range 6 do
    for n in List.range 6 do
      let masks := words m
      let p : Poly := masks.map fun s => (s,1)
      for s in masks do
        for a in words n do
          unless contained s (resizeMask m a)==(retained n s && contained (resizeMask n s) a) do
            throw (IO.userError "mask evaluation transport")
          pointChecks := pointChecks+1
      unless (resizePoly n p).length≤p.length do throw (IO.userError "resized row count")
      for a in words n do
        unless odd (eval a (resizePoly n p))==odd (eval (resizeMask m a) p) do
          throw (IO.userError "polynomial evaluation transport")
        termChecks := termChecks+1
  for m in [1,2,4,8] do
    let some rows := replay m 2 units unitSteps [] | throw (IO.userError "unit replay")
    for n in [1,2,4,8] do
      let resized := resizeRows n rows
      unless resized.contains (constant n 1) &&
          sparseSize resized≤sparseSize rows &&
          (rowsCode resized).length==(n+1)*sparseSize resized+resized.length do
        throw (IO.userError "unit trace resize")
      proofChecks := proofChecks+1
  for k in [1,2,3,4] do
    let m := 2*k+1
    let f := chain k
    let some rows := replay m 3 f (chainProof k) [] | throw (IO.userError "chain replay")
    for n in [m,m+1,m+3] do
      let r := resizeRows n rows
      unless r.contains (constant n 1) && sparseSize r≤sparseSize rows &&
          (rowsCode r).length==(n+1)*sparseSize r+r.length do
        throw (IO.userError "chain trace resize")
      proofChecks := proofChecks+1
  let mut gapChecks := 0
  for n in List.range 9 do
    let some rows := replay n n (compressedGapFormula n) compressedGapSteps [] | throw (IO.userError "compressed gap replay")
    unless Calculus.verify n n (compressedGapFormula n) compressedGapSteps && sparseSize rows==2^n+1 do
      throw (IO.userError "compressed gap size")
    gapChecks := gapChecks+1
  IO.println s!"{gapChecks} accepted two-instruction proofs with exponential replay size"
  IO.println s!"{pointChecks} mask identities, {termChecks} polynomial identities, {proofChecks} trace resize and explicit-length checks"
  IO.println "No polynomial explicit-row bound theorem instantiated, including arbitrary ambient proof dimensions."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.EncodedSizeTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.EncodedSizeTest.main
