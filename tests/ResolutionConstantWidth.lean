import PvsNP.ResolutionSharedJoin

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.ConstantWidthTest
open BooleanPolynomial.Calculus.Closure (boundedWidth clauseWidth clauseGates clauseTail clauseWire falseWord)
open PvsNP.CircuitCNF (constraints)
open VariableElimination (resolve holds)

def small : Formula := [[⟨100,true⟩,⟨200,true⟩],[⟨100,true⟩,⟨200,false⟩]]
def target : Clause := [⟨100,true⟩]
def vars := [100,200,200]

example : (remainingIndices vars target).length=1 := by decide

theorem entails : ∀ a : Nat→Bool,Residual.satisfies a small → holds a target := by
  intro a h
  have p := h [⟨100,true⟩,⟨200,true⟩] (by simp [small])
  have q := h [⟨100,true⟩,⟨200,false⟩] (by simp [small])
  simp [holds,target] at p q ⊢
  cases h1 : a 100 <;> cases h2 : a 200 <;> simp_all

theorem small_width : boundedWidth 3 small := by
  intro c hc
  simp [small] at hc
  rcases hc with rfl|rfl <;> decide

example : ∃ ss out,run small ss=some out ∧ Covered [target] out ∧
    ss.length+1≤2 ∧ boundedWidth 3 out := by
  apply local_split_on vars (by decide : vars.length≤3) _ _ _ small_width entails
    (unit_bit_falsifiable 100 true)
  · intro c hc l hl
    simp [small] at hc
    rcases hc with rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> decide
  · intro l hl
    simp [target] at hl
    subst l
    decide
  · exact fun c hc => ⟨c,hc,fun _ h => h⟩

example : run small [⟨200,0,1⟩]=some (small++[[⟨100,true⟩,⟨100,true⟩]]) := by decide

-- The first parent has a repeated positive pivot. Both full named
-- clause-falsity chains and their derived zero pins are provided.
def p : Clause := [⟨0,true⟩,⟨0,true⟩,⟨1,false⟩]
def q : Clause := [⟨0,false⟩,⟨2,true⟩]
def P : Nat := 3
def Q : Nat := 10
def F : Nat := 15
def gs := sharedResolveGates 0 P Q F p q
def z := joinOutput 0 P Q F p q
def prefixDB := constraints P (clauseGates P p)++constraints Q (clauseGates Q q)
def db := prefixDB++[unitBit (clauseWire P p) false,unitBit (clauseWire Q q) false]++
  constraints F gs

example : gs.length=5 := by decide
example : z=19 := by decide
example : PvsNP.CircuitCNF.WellFormed F gs := shared_resolve_wf (by decide) (by decide)

theorem db_width : boundedWidth 6 db := by
  have check : db.all (fun c => decide (clauseWidth c≤6))=true := by decide
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp check c hc)

theorem pbase : Covered [unitBit P true] db := singleton_covered (by decide)
theorem qbase : Covered [unitBit Q true] db := singleton_covered (by decide)
theorem pout : Covered [unitBit (clauseWire P p) false] db := singleton_covered (by decide)
theorem qout : Covered [unitBit (clauseWire Q q) false] db := singleton_covered (by decide)

theorem pfull : ∀ c∈constraints (P+1) (clauseTail P p),c∈db := by
  intro c hc
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  change c∈constraints P (PvsNP.CircuitCNF.Gate.constant true::clauseTail P p)
  exact List.mem_append_right _ hc

theorem qfull : ∀ c∈constraints (Q+1) (clauseTail Q q),c∈db := by
  intro c hc
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  change c∈constraints Q (PvsNP.CircuitCNF.Gate.constant true::clauseTail Q q)
  exact List.mem_append_right _ hc

example : ∃ ss out,run db ss=some out ∧ boundedWidth 6 out ∧
    Covered [unitBit z false] out ∧ ss.length≤349 :=
  shared_resolve_proof db_width (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) pbase qbase pfull qfull pout qout (fun c hc => List.mem_append_right _ hc)

def checkModels : Bool :=
  (PvsNP.CNF.ParityProjection.words 3).all fun w =>
    let a := fun i => w[i]?.getD false
    let b := PvsNP.CircuitCNF.run P a (clauseGates P p)
    let c := PvsNP.CircuitCNF.run Q b (clauseGates Q q)
    let d := PvsNP.CircuitCNF.run F c gs
    d z == falseWord a (resolve 0 p q)

example : checkModels=true := by decide

def main : IO Unit := do
  unless checkModels do throw (IO.userError "shared strip semantics")
  IO.println "Sparse-index two-clause gadget: one actual numbered step, duplicate local alphabet eliminated."
  IO.println s!"Repeated-pivot shared join: {p.length}+{q.length} parent occurrences, {gs.length} new gates, output wire {z}, all eight assignments agree."
  IO.println "Kernel-verified real numbered resolution trace with width at most six and at most 349 steps, assuming the previously established parent output pins."

end PvsNP.CNF.ResolutionProof.ConstantWidthTest

def main : IO Unit := PvsNP.CNF.ResolutionProof.ConstantWidthTest.main
