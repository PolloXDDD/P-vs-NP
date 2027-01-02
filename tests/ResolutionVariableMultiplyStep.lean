import PvsNP.ResolutionComplementWord

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.VariableMultiplyTest
open BooleanPolynomial (Poly eval)
open BooleanPolynomial.Calculus (reduce)
open BooleanPolynomial.Degree (odd)
open PvsNP.CircuitCNF (constraints WellFormed)
open ParityProjection (words value)

def x : Bits := [true,false,false]
def y : Bits := [false,true,false]
def xy : Bits := [true,true,false]
def p : Poly := [(x,1),(y,1),(xy,1)]
def raw : Poly := rawVarProduct 3 0 p
def r : Poly := reduce raw

theorem pf : BooleanPolynomial.Fits 3 p := by
  intro t ht
  simp [p] at ht
  rcases ht with rfl|rfl|rfl <;> decide

def a := allocatedRow 3 p
def oldGates := rowGates 3 p
def fresh := 3+oldGates.length
def oldDB : Formula := constraints 3 oldGates++[wireUnit a.output false]

theorem a_proved : a.Proved oldDB 3 p := by
  refine ⟨allocated_row_covered pf (fun _ hc => List.mem_append_left _ hc),?_⟩
  intro c hc
  have eq : c=wireUnit a.output false := by simpa using hc
  subst c
  exact ⟨_,List.mem_append_right _ (by simp),fun _ h => h⟩

theorem a_earlier : a.Earlier fresh := allocated_row_earlier 3 p

def rows : List Poly := [p]
def wires : List RowWires := [a]

theorem table : RowTable oldDB 3 fresh rows wires := by
  refine ⟨rfl,?_⟩
  intro i t ht
  cases i with
  | zero =>
    have e : t=p := (Option.some.inj ht).symm
    subst t
    exact ⟨a,rfl,pf,a_proved,a_earlier⟩
  | succ i => change none=some t at ht; contradiction

example : raw=[(x,1),(xy,1),(xy,1)] := by decide
example : r=[(x,1)] := by decide

example : ∃ extra : List PvsNP.CircuitCNF.Gate,
    let gs := variableRawBase 3 fresh 0 a p++extra
    WellFormed fresh gs ∧ gs.length≤rawVarGateCost 3 p.length ∧
    (variableRawResult 3 fresh 0 a p).Earlier (fresh+gs.length) ∧
    ∃ ss out,run (oldDB++constraints fresh gs) ss=some out ∧
      ss.length≤rawVarProofCost 3 p.length ∧
      (variableRawResult 3 fresh 0 a p).Proved out 3 raw :=
  allocated_raw_variable_product (by decide) (by decide) pf a_proved a_earlier

/-- The real degree cap accepts the reduced degree-one result,
although two raw terms have degree two and cancel. -/
example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
    WellFormed fresh gs ∧ gs.length≤variableGateCost 3 p.length ∧
    run (oldDB++constraints fresh gs) ss=some out ∧
    ss.length≤variableProofCost 3 p.length ∧
    RowTable out 3 (fresh+gs.length) (rows++[r]) (wires++[w]) :=
  simulate_variable_step (f := []) (d := 1) (j := 0) (l := ⟨0,false⟩)
    (p := p) (r := r) (by decide) table rfl rfl (by decide)

def empty : RowWires := allocatedRow 1 []
def emptyDB : Formula := constraints 1 (rowGates 1 [])

theorem emptyProved : empty.Proved emptyDB 1 [] := by
  have cov : empty.Covered emptyDB 1 [] := allocated_row_covered (by intro t ht; simp at ht)
    (fun _ hc => hc)
  exact ⟨cov,cov.2.2.1⟩

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
    WellFormed 2 gs ∧ gs.length≤variableGateCost 1 0 ∧ w.Earlier (2+gs.length) ∧
    ∃ ss out,run (emptyDB++constraints 2 gs) ss=some out ∧
      ss.length≤variableProofCost 1 0 ∧ w.Proved out 1 [] := by
  exact allocated_variable_product (n := 1) (i := 0) (fresh := 2) (p := []) (a := empty)
    (by decide) (by decide) (by intro t ht; simp at ht) emptyProved (allocated_row_earlier 1 [])

def main : IO Unit := do
  unless oldGates.length==11 && (variableRawBase 3 fresh 0 a p).length==23 &&
      raw==[(x,1),(xy,1),(xy,1)] && r==[(x,1)] do
    throw (IO.userError "raw product row")
  unless (BooleanPolynomial.Calculus.next 3 0 [] rows (.multiply 0 ⟨0,false⟩)).isNone &&
      (BooleanPolynomial.Calculus.next 3 1 [] rows (.multiply 1 ⟨0,false⟩)).isNone &&
      (BooleanPolynomial.Calculus.next 3 1 [] rows (.multiply 0 ⟨3,false⟩)).isNone do
    throw (IO.userError "source degree, reference or variable guard")
  let mut models := 0
  for bits in words 3 do
    let gs := oldGates++variableRawBase 3 fresh 0 a p
    let out := PvsNP.CircuitCNF.run 3 (value bits) gs
    let res := variableRawResult 3 fresh 0 a p
    unless out a.output==odd (eval bits p) &&
      out res.output==odd (eval bits raw) &&
      out res.output==(out a.output && value bits 0) &&
      odd (eval bits raw)==odd (eval bits r) do
      throw (IO.userError "raw product evaluation")
    if !out a.output then
      models := models+1
      unless !out res.output do throw (IO.userError "variable zero transport")
  unless models==2 do throw (IO.userError "old zero unit models")
  let mut cases := 0
  let key : Bits→Nat := fun bs => bs.foldl (fun n b => n*2+if b then 1 else 0) 0
  for s in words 3 do
    for t in words 3 do
      for i in List.range 3 do
        let p' : Poly := [(s,-3),(t,2),(s,5),(t,-1)]
        let q' := rawVarProduct 3 i p'
        unless q'.length==p'.length && oddTerms q'==(oddTerms p').map (variableTerm 3 i) do
          throw (IO.userError "odd signed term alignment")
        let c := reduce (rawComplementProduct 3 i p')
        unless normalizeFactors true (polynomialWord key c)==normalizeFactors true (polynomialWord key (p'++q')) &&
            normalizeFactors true (polynomialWord (fun _ => 0) c)==
              normalizeFactors true (polynomialWord (fun _ => 0) (p'++q')) do
          throw (IO.userError "signed complement word")
        cases := cases+1
  IO.println "Kernel-checked raw and reduced variable rule, actual degree-one source step, empty row, chronology and malformed guards."
  IO.println s!"34 concrete base gates, all eight assignments (two old-zero models); {cases} signed term alignment and complement word cases."

end PvsNP.CNF.ResolutionProof.VariableMultiplyTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.VariableMultiplyTest.main
