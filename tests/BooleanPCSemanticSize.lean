import PvsNP.BooleanPCSemanticDensity

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SemanticSizeTest
open Degree
open ParityProjection (words)
open PvsNP.CircuitCNF (Gate)
open VariableElimination (strip resolve)

-- A genuine chronological source row. The multiplier is not a premise.
def p : Poly := reduce (varPoly 3 0++varPoly 3 1)
def q : Poly := reduce (constant 3 1++varPoly 3 1++varPoly 3 2)

theorem pfit : Fits 3 p := fits_reduce (fits_append' (fits_variable _ _) (fits_variable _ _))
theorem qfit : Fits 3 q := fits_reduce (fits_append' (fits_append' (fits_constant _ _) (fits_variable _ _)) (fits_variable _ _))

theorem start : Chronological 3 3 [p] [p] :=
  .snoc .nil (.input (by simp) (fun _ _ => rfl))
    (full_cap_of_fits pfit) (normal_reduce _)

example : ∃ rows,Chronological 3 3 [p] ([p]++rows) ∧
    reduce (mul p q)∈[p]++rows ∧ rows.length≤16 ∧ sparseSize rows≤42 := by
  have h := start.append_polynomial (p := p) (q := q) (by simp) qfit (show NormalRow q from normal_reduce _).2
  exact h

example : ∃ rows,Chronological 3 3 [p] ([p]++rows) ∧
    reduce (mul p (monomial [false,false,false]))∈[p]++rows ∧
    rows.length≤4 ∧ sparseSize rows≤8 :=
  start.append_monomial (by simp) (by decide)

example : ∃ rows,Chronological 3 3 [p] ([p]++rows) ∧
    reduce (mul p [])∈[p]++rows ∧ rows.length≤1 ∧ sparseSize rows≤0 :=
  start.append_polynomial (by simp) (by simp [Fits]) (by simp)

def mulCheck : Bool :=
  (words 3).all fun a =>
    odd (eval a (reduce (mul p q)))==(odd (eval a p) && odd (eval a q))

example : mulCheck=true := by decide

-- Actual registered extension proof. The two definition rows are
-- used by numbered steps, so the transported proof must erase them.
def f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def N := (formulaCode f).length
def cert : ExtendedResolution.Certificate :=
  ⟨[⟨1,0,0,2⟩],[⟨0,0,3⟩,⟨0,2,1⟩,⟨N,4,5⟩]⟩

theorem checked : ExtendedResolution.verify f cert=true := by decide
example : erDensityValue 1 f cert=2 := by decide

theorem fbound : BooleanPolynomial.Bounded 1 f := by
  intro c hc l hl
  simp [f] at hc
  rcases hc with rfl|rfl <;> simp at hl <;> subst l <;> decide

example : ∃ rows,RefutingTrace 1 1 (polynomialInputs 1 f) rows ∧
    sparseSize rows≤115 := by
  have h := er_semantic_trace fbound (by decide : 1≤(formulaCode f).length)
    checked ((er_density_exact checked).mpr (by decide : erDensityValue 1 f cert≤2))
  exact h

example : ¬ERSemanticDensity 1 f cert 1 := by
  intro den
  have h := (er_density_exact checked).mp den
  exact (by decide : ¬erDensityValue 1 f cert≤1) h

-- Repeated pivots and an actual shared nonlinear circuit.
def gs : List Gate :=
  [.binary 0 1 (· && ·),.binary 3 2 (· && ·),.binary 3 4 (· && ·)]
def pos : Clause := [⟨3,true⟩,⟨3,true⟩,⟨4,false⟩]
def neg : Clause := [⟨3,false⟩,⟨5,true⟩]
def S := semanticRow 3 6 3 gs
def resolveCheck : Bool :=
  (words 3).all fun a =>
    odd (eval a (reduce (reduce (mul (S pos) (S (strip 3 neg)))++
      reduce (mul (S neg) (S (strip 3 pos))))))==odd (eval a (S (resolve 3 pos neg)))

example : resolveCheck=true := by decide

-- Compact OR chains can expand to exponentially many F2 terms.
-- These rows are semantic expansions, not a claim about solver cost.
def smallOR : List Gate := [.binary 0 1 (· || ·),.binary 3 2 (· || ·)]
example : (semanticRow 3 5 3 smallOR [⟨4,false⟩]).length=7 := by decide
example : (semanticRow 3 5 3 smallOR [⟨4,true⟩]).length=8 := by decide

def largeOR : List Gate :=
  [.binary 0 1 (· || ·),.binary 8 2 (· || ·),.binary 9 3 (· || ·),
   .binary 10 4 (· || ·),.binary 11 5 (· || ·),.binary 12 6 (· || ·),.binary 13 7 (· || ·)]

def main : IO Unit := do
  unless mulCheck && resolveCheck && ExtendedResolution.verify f cert do
    throw (IO.userError "semantic replay regression")
  let d := erDensityValue 1 f cert
  unless d==2 do throw (IO.userError "density mismatch")
  let negTerms := (semanticRow 8 15 8 largeOR [⟨14,false⟩]).length
  let posTerms := (semanticRow 8 15 8 largeOR [⟨14,true⟩]).length
  unless negTerms==255 && posTerms==256 do throw (IO.userError "OR expansion")
  IO.println s!"Eight multiplication checks; source {p.length} terms, multiplier {q.length} terms, product {(reduce (mul p q)).length} terms."
  IO.println "Kernel-instantiated chronological bounds for arbitrary product, empty support and zero multiplier."
  IO.println s!"Actual accepted ER proof: {cert.steps.length} steps, {(ExtendedResolution.encode cert).length} bits, exact all-strip semantic density {d}, transported sparse budget 115."
  IO.println "Eight nonlinear repeated-pivot resolution checks."
  IO.println s!"Seven OR gates: negative literal row {negTerms} terms, positive literal row {posTerms} terms."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SemanticSizeTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.SemanticSizeTest.main
