import PvsNP.ResolutionComplementEquality

set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof.SumEqualityTest
open BooleanPolynomial (Poly)
open BooleanPolynomial.Calculus (reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def p : Poly := [([true,false],1),([false,true],1),([true,true],1)]
def q : Poly := [([false,true],1)]
def r := reduce (p++q)
def a := allocatedRow 2 p
def bStart := 2+(rowGates 2 p).length
def b := allocatedRow bStart q
def fresh := bStart+(rowGates bStart q).length
def db := constraints 2 (rowGates 2 p)++constraints bStart (rowGates bStart q)

theorem pf : BooleanPolynomial.Fits 2 p := by
  intro t ht
  simp [p] at ht
  rcases ht with rfl|rfl|rfl <;> decide

theorem qf : BooleanPolynomial.Fits 2 q := by
  intro t ht
  simp [q] at ht
  subst t
  decide

theorem ac : a.Covered db 2 p := allocated_row_covered pf (fun _ h => List.mem_append_left _ h)
theorem bc : b.Covered db 2 q := allocated_row_covered qf (fun _ h => List.mem_append_right _ h)
theorem ae : a.Earlier fresh := (allocated_row_earlier 2 p).mono (by decide)
theorem be : b.Earlier fresh := allocated_row_earlier bStart q

example : ∃ extra : List PvsNP.CircuitCNF.Gate,
      let gs := sumEqualityBase fresh a b r++extra
      WellFormed fresh gs ∧ gs.length≤sumEqualityGateCost 2 p.length q.length r.length ∧
      (sumTargetResult fresh a b r).Earlier (fresh+gs.length) ∧
      sumDirectWire fresh a b r<fresh+gs.length ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤sumEqualityProofCost 2 p.length q.length r.length ∧
        (sumTargetResult fresh a b r).Covered out 2 r ∧
        GateRows out (sumDirectWire fresh a b r) (xorGate a.output b.output) ∧
        WireEq out (sumTargetResult fresh a b r).output (sumDirectWire fresh a b r) :=
  allocated_add_equality (by decide) pf qf ac bc ae be

def checkSum (left right : RowWires) (s : Poly) : Bool :=
  (ParityProjection.words 2).all fun bits =>
    let x := ParityProjection.value bits
    let old := PvsNP.CircuitCNF.run 2 x (rowGates 2 p)
    let old := PvsNP.CircuitCNF.run bStart old (rowGates bStart q)
    let v := PvsNP.CircuitCNF.run fresh old (sumEqualityBase fresh left right s)
    let direct := sumDirectWire fresh left right s
    v direct == Bool.xor (old left.output) (old right.output) &&
      v direct == v (sumTargetResult fresh left right s).output

example : checkSum a b r=true := by decide
example : checkSum a a []=true := by decide
example : checkSum b b []=true := by decide

def comp := reduce (rawComplementProduct 2 0 p)
example : comp=[([true,true],1),([false,true],1)] := by decide

example : ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires, ∃ t z : Nat,
      WellFormed fresh gs ∧ gs.length≤complementEqualityGateCost 2 p.length comp.length ∧
      w.Earlier (fresh+gs.length) ∧ t<fresh+gs.length ∧ z<fresh+gs.length ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤complementEqualityProofCost 2 p.length comp.length ∧
        w.Covered out 2 comp ∧ GateRows out t (.unary 0 Bool.not) ∧
        GateRows out z (andGate a.output t) ∧ WireEq out w.output z :=
  allocated_complement_equality (by decide) (by decide) pf ac ae

end PvsNP.CNF.ResolutionProof.SumEqualityTest

def main : IO Unit := IO.println "Independent nonzero operands and two alias cases: 12 assignment checks; arbitrary sum and complement equality kernel-checked without old zero units."
