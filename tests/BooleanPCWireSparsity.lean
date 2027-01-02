import PvsNP.BooleanPCWireSparsity

set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.WireSparsityTest
open Degree
open ParityProjection (words)
open PvsNP.CircuitCNF (Gate)
open VariableElimination (strip)

def gs : List Gate :=
  [.binary 0 1 (· || ·),.binary 3 2 (· && ·),.binary 3 4 (· ^^ ·)]

def W := chargedWires 3 6 3 gs
def S := semanticRow 3 6 3 gs
def K := wireDensityValue 3 3 gs

def repetition : Clause := [⟨3,false⟩,⟨3,false⟩,⟨3,false⟩,⟨3,false⟩]
def tautology : Clause := [⟨3,true⟩,⟨3,false⟩,⟨4,true⟩]

example : clauseWidth repetition=1 := by decide
example : (S repetition).length=3 := by decide
example : S tautology=[] := by decide
example : K=6 := by decide

def lits : Clause := (List.range 6).flatMap fun i => [⟨i,false⟩,⟨i,true⟩]
def clauses : List Clause :=
  [[] , repetition, tautology]++lits.map (fun l => [l])++
    lits.flatMap (fun l => lits.map (fun r => [l,r]))

def clauseCheck (c : Clause) : Bool :=
  let q := scopedProduct 3 W c (InterfaceTable.clauseScope c)
  (q.length==(S c).length) && ((S c).length≤(K+1)^clauseWidth c) &&
    (words 3).all (fun a => odd (eval a q)==odd (eval a (S c)))

-- Exact accepted checker and all-strip width/density relation.
def f : Formula := [[⟨0,true⟩],[⟨0,false⟩]]
def N := (formulaCode f).length
def cert : ExtendedResolution.Certificate :=
  ⟨[⟨1,0,0,2⟩],[⟨0,0,3⟩,⟨0,2,1⟩,⟨N,4,5⟩]⟩
def out := (ResolutionProof.run (cert.extended N f) cert.steps).getD []
theorem checked : ExtendedResolution.verify f cert=true := by decide
theorem width2 : ERWidth f cert 2 := by
  have h : out.all (fun c => decide (clauseWidth c≤2))=true := by decide
  exact ⟨out,by decide,fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)⟩

example : erWireDensity 1 f cert=1 := by decide
example : erDensityValue 1 f cert≤(erWireDensity 1 f cert+1)^2 :=
  er_density_le_wire_power checked width2

def orChain : List Gate :=
  [.binary 0 1 (· || ·),.binary 8 2 (· || ·),.binary 9 3 (· || ·),
   .binary 10 4 (· || ·),.binary 11 5 (· || ·),.binary 12 6 (· || ·),.binary 13 7 (· || ·)]

def main : IO Unit := do
  unless clauses.all clauseCheck do throw (IO.userError "scoped expansion")
  let exact := (List.range 6).all fun i =>
    (wireNetwork 3 3 (varPoly 3) gs i).length==(W i).length
  unless exact do throw (IO.userError "forward/backward size")
  let maxOR := wireDensityValue 8 8 orChain
  unless maxOR==255 do throw (IO.userError "OR density")
  IO.println s!"Checked {clauses.length} clause shapes across eight assignments, including duplicates, tautology, empty and signed pairs; shared circuit density {K}."
  IO.println s!"Four repeated literals have width {clauseWidth repetition}, row {(S repetition).length} terms; tautological expansion {(S tautology).length}."
  IO.println "Six normalized forward/backward wire term counts agree."
  IO.println s!"Actual ER certificate: width 2, wire density {erWireDensity 1 f cert}, all-strip density {erDensityValue 1 f cert}, kernel bound 4."
  IO.println s!"Seven-gate OR chain: maximum semantic wire density {maxOR}."

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.WireSparsityTest

def main : IO Unit := PvsNP.CNF.BooleanPolynomial.Calculus.Closure.WireSparsityTest.main
