import PvsNP.ResolutionPolynomialAllocatedReduction

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.PolynomialReductionTest
open BooleanPolynomial (Poly coefficient eval)
open BooleanPolynomial.Calculus (reduce)
open BooleanPolynomial.Degree (odd)
open ParityProjection (words value)
open PvsNP.CircuitCNF (constraints WellFormed)

def s : Bits := [true,false]
def t : Bits := [false,true]
def c : Bits := [false,false]
def u : Bits := [true,true]
def sample : Poly := [(s,-3),(t,2),(c,1),(s,5),(u,-1),(c,-2),(u,1),(t,-3)]

theorem sample_fits : BooleanPolynomial.Fits 2 sample := by
  intro z hz
  simp [sample] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

example : ∃ extra : List PvsNP.CircuitCNF.Gate,
    let gs := reductionBase 2 sample++extra
    WellFormed 2 gs ∧
    gs.length≤reductionGateCost 2 sample ∧
    EqProof (constraints 2 gs) (rowOutput 2 sample)
      (rowOutput (reducedRowStart 2 sample) (reduce sample))
      (polynomialCompareCost 2 sample.length (reduce sample).length) :=
  allocated_polynomial_reduction (Nat.le_refl _) sample_fits

example : (t,1)∈reduce sample := by
  apply (reduce_support_iff t sample).mpr
  decide

example : (s,1)∉reduce sample := by decide

example : rowOutput 2 sample=21 := by decide
example : rowOutput (reducedRowStart 2 sample) (reduce sample)=27 := by decide

def key (b : Bits) : Nat :=
  b.foldl (fun n x => n*2+if x then 1 else 0) 0

def main : IO Unit := do
  let reduced := reduce sample
  unless reduced.length==2 && odd (coefficient t sample) && odd (coefficient c sample) &&
      !odd (coefficient s sample) && !odd (coefficient u sample) do
    throw (IO.userError "signed coefficients")
  let gates := reductionBase 2 sample
  unless gates.length==26 do throw (IO.userError "allocated row gate count")
  for a in words 2 do
    let out := PvsNP.CircuitCNF.run 2 (value a) gates
    unless out (rowOutput 2 sample)==odd (eval a sample) &&
      out (rowOutput (reducedRowStart 2 sample) reduced)==odd (eval a reduced) do
      throw (IO.userError "row circuit evaluation")
  let mut trials := 0
  for a in words 2 do
    for b in words 2 do
      for i in [-3,-2,-1,0,1,2,3] do
        for j in [-3,-2,-1,0,1,2,3] do
          let p : Poly := [(a,i),(b,j),(a,-1),(b,2)]
          unless normalizeFactors true (polynomialWord key p)==
              normalizeFactors true (polynomialWord key (reduce p)) &&
            normalizeFactors true (polynomialWord (fun _ => 0) p)==
              normalizeFactors true (polynomialWord (fun _ => 0) (reduce p)) do
            throw (IO.userError "coefficient reduction/key collision")
          trials := trials+1
  IO.println s!"{trials} signed coefficient cases, with both injective and constant keys."
  IO.println "26 original/reduced row gates, all four assignments agree with actual polynomial evaluation."
  IO.println "Kernel-checked entire fresh allocation and actual numbered equality proof; signed support membership."

end PvsNP.CNF.ResolutionProof.PolynomialReductionTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.PolynomialReductionTest.main
