import PvsNP.ResolutionPolynomialFinal

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.ComplementMultiplyTest
open BooleanPolynomial (Poly eval)
open BooleanPolynomial.Calculus (reduce)
open BooleanPolynomial.Degree (odd)
open PvsNP.CircuitCNF (constraints WellFormed)
open ParityProjection (words value)

def x : Bits := [true,false,false]
def y : Bits := [false,true,false]
def xy : Bits := [true,true,false]
def p : Poly := [(x,1),(y,1),(xy,1)]
def q := rawVarProduct 3 0 p
def r := reduce (rawComplementProduct 3 0 p)

theorem pf : BooleanPolynomial.Fits 3 p := by
  intro t ht
  simp [p] at ht
  rcases ht with rfl|rfl|rfl <;> decide

def a := allocatedRow 3 p
def oldGates := rowGates 3 p
def fresh := 3+oldGates.length
def oldDB : Formula := constraints 3 oldGates++[wireUnit a.output false]

theorem aProved : a.Proved oldDB 3 p := by
  refine ⟨allocated_row_covered pf (fun _ hc => List.mem_append_left _ hc),?_⟩
  intro c hc
  have eq : c=wireUnit a.output false := by simpa using hc
  subst c
  exact ⟨_,List.mem_append_right _ (by simp),fun _ h => h⟩

theorem aEarlier : a.Earlier fresh := allocated_row_earlier 3 p

def rows : List Poly := [p]
def wires : List RowWires := [a]

theorem table : RowTable oldDB 3 fresh rows wires := by
  refine ⟨rfl,?_⟩
  intro i t ht
  cases i with
  | zero =>
    have e : t=p := (Option.some.inj ht).symm
    subst t
    exact ⟨a,rfl,pf,aProved,aEarlier⟩
  | succ i => change none=some t at ht; contradiction

example : (y,1)∈r ∧ (xy,1)∈r ∧ r.length=2 := by decide

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
    WellFormed fresh gs ∧ gs.length≤complementGateCost 3 p.length ∧
    w.Earlier (fresh+gs.length) ∧
    ∃ ss out,run (oldDB++constraints fresh gs) ss=some out ∧
      ss.length≤complementProofCost 3 p.length ∧ w.Proved out 3 r :=
  allocated_complement_product (by decide) (by decide) pf aProved aEarlier

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
    WellFormed fresh gs ∧ gs.length≤multiplyGateCost 3 p.length ∧
    run (oldDB++constraints fresh gs) ss=some out ∧
    ss.length≤multiplyProofCost 3 p.length ∧
    RowTable out 3 (fresh+gs.length) (rows++[r]) (wires++[w]) :=
  simulate_multiply_step (f := []) (d := 2) (j := 0) (l := ⟨0,true⟩)
    (p := p) (r := r) (by decide) table rfl (by decide)

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
    WellFormed fresh gs ∧ gs.length≤multiplyGateCost 3 p.length ∧
    run (oldDB++constraints fresh gs) ss=some out ∧
    ss.length≤multiplyProofCost 3 p.length ∧
    RowTable out 3 (fresh+gs.length) (rows++[reduce q]) (wires++[w]) :=
  simulate_multiply_step (f := []) (d := 1) (j := 0) (l := ⟨0,false⟩)
    (p := p) (r := reduce q) (by decide) table rfl (by decide)

def empty := allocatedRow 1 []
def emptyDB := constraints 1 (rowGates 1 [])

theorem emptyProved : empty.Proved emptyDB 1 [] := by
  have cov : empty.Covered emptyDB 1 [] := allocated_row_covered (by intro t ht; simp at ht)
    (fun _ hc => hc)
  exact ⟨cov,cov.2.2.1⟩

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
    WellFormed 2 gs ∧ gs.length≤complementGateCost 1 0 ∧ w.Earlier (2+gs.length) ∧
    ∃ ss out,run (emptyDB++constraints 2 gs) ss=some out ∧
      ss.length≤complementProofCost 1 0 ∧ w.Proved out 1 [] :=
  allocated_complement_product (n := 1) (i := 0) (fresh := 2) (p := []) (a := empty)
    (by decide) (by decide) (by intro t ht; simp at ht) emptyProved (allocated_row_earlier 1 [])

def arithmetic : List BooleanPolynomial.Calculus.Step :=
  [.multiply 0 ⟨0,false⟩,.multiply 0 ⟨0,true⟩,.add 1 2,.add 0 3]
def p3 := reduce (reduce q++r)
def completed : List Poly := [p,reduce q,r,p3,[]]

theorem replayOk : BooleanPolynomial.Calculus.replay 3 2 [] arithmetic rows=some completed := by decide

theorem capRows : ∀ t∈completed,t.length≤3 := by
  intro t ht
  have h : completed.all (fun t => t.length≤3)=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out more,
    WellFormed fresh gs ∧ gs.length≤derivedGateCost 3 3*arithmetic.length ∧
    run (oldDB++constraints fresh gs) ss=some out ∧
    ss.length≤derivedProofCost 3 3*arithmetic.length ∧
    more.length=arithmetic.length ∧ RowTable out 3 (fresh+gs.length) completed (wires++more) := by
  apply simulate_derived_replay (by decide) table _ replayOk capRows
  intro s hs
  simp [arithmetic] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> trivial

-- Explicit concrete base blocks. The full theorem also allocates the
-- canonical comparison plans, whose nonconstructive witness is not
-- executed by this circuit test.
def rawG := variableRawBase 3 fresh 0 a p
def b := variableRawResult 3 fresh 0 a p
def next := fresh+rawG.length
def compG := sumTargetBase next a b r
def result := sumTargetResult next a b r

def one := BooleanPolynomial.constant 2 1
def oneRow := allocatedRow 2 one
def oneDB := constraints 2 (rowGates 2 one)++[wireUnit oneRow.output false]

theorem oneFits : BooleanPolynomial.Fits 2 one := by
  intro t ht
  change t∈[([false,false],1)] at ht
  have e : t=([false,false],1) := by simpa using ht
  subst t
  decide

theorem oneProved : oneRow.Proved oneDB 2 one := by
  refine ⟨allocated_row_covered oneFits (fun _ hc => List.mem_append_left _ hc),?_⟩
  intro c hc
  have e : c=wireUnit oneRow.output false := by simpa using hc
  subst c
  exact ⟨_,List.mem_append_right _ (by simp),fun _ h => h⟩

example : ∃ ss out,run oneDB ss=some out ∧ ss.length≤localSteps 6 3+1 ∧ []∈out :=
  constant_one_refutation oneProved

def main : IO Unit := do
  unless run [wireUnit 7 true,wireUnit 7 false] [⟨7,0,1⟩]==
      some [wireUnit 7 true,wireUnit 7 false,[]] do
    throw (IO.userError "actual final unit resolution")
  unless (BooleanPolynomial.Calculus.next 3 2 [] rows (.multiply 0 ⟨0,true⟩))==some r &&
      (BooleanPolynomial.Calculus.next 3 1 [] rows (.multiply 0 ⟨0,true⟩)).isNone &&
      (BooleanPolynomial.Calculus.next 3 2 [] rows (.multiply 0 ⟨3,true⟩)).isNone &&
      (BooleanPolynomial.Calculus.next 3 2 [] rows (.multiply 1 ⟨0,true⟩)).isNone do
    throw (IO.userError "actual source guards")
  let gs := oldGates++rawG++compG
  unless gs.length==49 do throw (IO.userError "actual base gate count")
  let mut models := 0
  for bits in words 3 do
    let out := PvsNP.CircuitCNF.run 3 (value bits) gs
    unless out a.output==odd (eval bits p) && out b.output==odd (eval bits q) &&
      out result.output==odd (eval bits r) && out result.output==(out a.output && !value bits 0) do
      throw (IO.userError "complement circuit")
    if !out a.output then
      models := models+1
      unless !out result.output do throw (IO.userError "complement zero transport")
  unless models==2 do throw (IO.userError "old zero models")
  IO.println "Kernel-checked complete complement step, empty case, unified both literal signs and four-instruction arithmetic replay."
  IO.println "49 concrete base gates, eight assignment checks (two old-zero models); actual source guards and final empty clause checked."

end PvsNP.CNF.ResolutionProof.ComplementMultiplyTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.ComplementMultiplyTest.main
