import PvsNP.ResolutionLiteralEquality
import PvsNP.ResolutionPolynomialFinal

/-! Build the exact source clause polynomial in suffix order.
The independently allocated reverse-order falsity circuit uses
the same suffix order; its zero follows from the original clause,
not from any arithmetic premise. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly constant clauseFalse)
open BooleanPolynomial.Calculus (reduce fits_reduce)
open BooleanPolynomial.Calculus.Closure (clauseGates clauseTail clauseWire literalGate joinGate)
open PvsNP.CircuitCNF (constraints WellFormed)

theorem constant_one_pin {db : Formula} {n : Nat} {w : RowWires}
    (h : w.Covered db n (constant n 1)) : PinProof db w.output true (localSteps 6 3) := by
  rcases w with ⟨start,ms⟩
  obtain ⟨m,hm,hf⟩ := constant_one_alignment h.1
  change ms=[m] at hm
  subst ms
  have mv := h.2.1 m (by simp)
  have mb : BlockRows db false m.start m.factors := by
    apply block_rows
    intro c hc
    apply mv.2.2.2
    change c∈constraints m.start (planGates false m.start (m.factors::m.states))
    rw [plan_constraints_cons]
    exact List.mem_append_left _ hc
  have one : WirePin db m.output true := by
    unfold MonomialPlan.output blockOutput
    rw [hf]
    exact mb.1
  have xor : GateRows db (start+1) (xorGate start m.output) := h.2.2.2.1
  exact compose_xor_pins xor h.2.2.1 one

theorem clause_tail_append (a : Nat) (c e : Clause) :
    clauseTail a (c++e)=clauseTail a c++clauseTail (clauseWire a c) e := by
  induction c generalizing a with
  | nil => simp [clauseTail,clauseWire]
  | cons l ls ih =>
    have endEq : clauseWire a (l::ls)=clauseWire (a+2) ls := by
      simp [clauseWire]; omega
    simp only [List.cons_append,clauseTail,ih,endEq]

theorem reverse_clause_gates (a : Nat) (l : Literal) (c : Clause) :
    clauseGates a (l::c).reverse=clauseGates a c.reverse++
      [literalGate l,joinGate (clauseWire a c.reverse) (clauseWire a c.reverse+1)] := by
  simp [List.reverse_cons,clauseGates,clause_tail_append,clauseTail]

theorem reverse_clause_wire (a : Nat) (l : Literal) (c : Clause) :
    clauseWire a (l::c).reverse=clauseWire a c.reverse+2 := by
  simp [clauseWire]; omega

theorem clause_gates_end (a : Nat) (c : Clause) :
    a+(clauseGates a c).length=clauseWire a c+1 := by
  rw [BooleanPolynomial.Calculus.Closure.clause_gates_length,clauseWire]
  omega

def clauseRowGateCost (n : Nat) : Clause→Nat
  | [] => n+3
  | l::c => clauseRowGateCost n c+clauseStepGateCost n l c

def clauseRowProofCost (n : Nat) : Clause→Nat
  | [] => localSteps 6 3+2*localSteps 2 2
  | l::c => clauseRowProofCost n c+clauseStepProofCost n l c

/-- An actual reversed falsity circuit already exists in the
database; its wire indices precede the new row allocation.
The exact reduced source polynomial is constructed recursively,
and its equality to the existing circuit is checked. -/
theorem allocated_clause_row {db : Formula} {n a fresh : Nat} {c : Clause}
    (le : n≤fresh) (bd : ∀ l∈c,l.index<n)
    (past : clauseWire a c.reverse<fresh)
    (gates : ∀ f∈constraints a (clauseGates a c.reverse),f∈db) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
      WellFormed fresh gs ∧ gs.length≤clauseRowGateCost n c ∧
      w.Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤clauseRowProofCost n c ∧
        w.Covered out n (reduce (clauseFalse n c)) ∧ WireEq out w.output (clauseWire a c.reverse) := by
  induction c generalizing db fresh with
  | nil =>
    have e : reduce (clauseFalse n [])=constant n 1 := rfl
    let gs := rowGates fresh (constant n 1)
    let w := allocatedRow fresh (constant n 1)
    let ext := db++constraints fresh gs
    have fit := BooleanPolynomial.fits_constant n 1
    have cov : w.Covered ext n (constant n 1) :=
      allocated_row_covered fit (fun f hf => List.mem_append_right _ hf)
    have head : GateRows db a (.constant true) :=
      actual_gate_rows (j := 0) (gs := clauseGates a ([] : Clause)) rfl gates
    have aPin : WirePin ext a true := (constant_pin head).extend (fun f hf => List.mem_append_left _ hf)
    obtain ⟨ps,mid,ok,len,pin⟩ := constant_one_pin cov
    obtain ⟨qs,out,done,bound,eq⟩ := compose_equal_pins pin (aPin.extend (run_subset ok))
    refine ⟨gs,w,row_gates_wf le fit,?_,allocated_row_earlier _ _,ps++qs,out,
      ?_,?_,?_,?_⟩
    · have z := row_gates_length (start := fresh) fit
      change gs.length≤n+3
      change gs.length≤(n+2)*1+1 at z
      omega
    · rw [run_append,ok]
      exact done
    · simp only [List.length_append,clauseRowProofCost]
      omega
    · rw [e]
      exact (cov.extend (run_subset ok)).extend (run_subset done)
    · simpa [clauseWire] using eq
  | cons l c ih =>
    let u := clauseWire a c.reverse
    have ueq : clauseWire a (l::c).reverse=u+2 := reverse_clause_wire _ _ _
    have upast : u<fresh := by omega
    have split : ∀ f∈constraints a (clauseGates a c.reverse)++
      constraints (u+1) [literalGate l,joinGate u (u+1)],f∈db := by
      intro f hf
      apply gates
      rw [reverse_clause_gates,ExtendedResolution.constraints_append,clause_gates_end]
      exact hf
    have left : ∀ f∈constraints a (clauseGates a c.reverse),f∈db :=
      fun f hf => split f (List.mem_append_left _ hf)
    have right : ∀ f∈constraints (u+1) [literalGate l,joinGate u (u+1)],f∈db :=
      fun f hf => split f (List.mem_append_right _ hf)
    have lit : GateRows db (u+1) (literalGate l) :=
      actual_gate_rows (j := 0) (gs := [literalGate l,joinGate u (u+1)]) rfl right
    have join : GateRows db (u+2) (andGate u (u+1)) :=
      actual_gate_rows (j := 1) (gs := [literalGate l,joinGate u (u+1)]) rfl right
    obtain ⟨gs,w,wf,len,ear,ps,mid,ok,pl,cov,eq⟩ :=
      ih le (fun k hk => bd k (by simp [hk])) upast left
    have inc : ∀ f∈db,f∈mid := fun f hf => run_subset ok f (List.mem_append_left _ hf)
    obtain ⟨hs,result,hw,hl,he,qs,out,done,ql,rc,rel⟩ :=
      allocated_clause_step (by omega : n≤fresh+gs.length) (bd l (by simp)) cov ear
        eq (lit.extend inc) (join.extend inc)
    obtain ⟨ss,final,checked,count,covered⟩ := join_gate_runs ok done
    refine ⟨gs++hs,result,BooleanPolynomial.Calculus.Closure.wf_append wf hw,?_,?_,
      ss,final,checked,?_,rc.extend covered,?_⟩
    · simp only [List.length_append,clauseRowGateCost]
      omega
    · simpa only [List.length_append,Nat.add_assoc] using he
    · simp only [clauseRowProofCost,count]
      omega
    · rw [ueq]
      exact rel.extend covered

def clauseInputGateCost (n : Nat) (c : Clause) : Nat :=
  1+2*c.length+clauseRowGateCost n c

def clauseInputProofCost (n : Nat) (c : Clause) : Nat :=
  5*c.length+clauseRowProofCost n c+localSteps 3 2

/-- Input constructor from the actual original CNF clause. Its
reversed circuit is constrained by its real gate CNFs. Subsumption
uses the same source clause in reverse order. No zero unit is
introduced by fiat. -/
theorem allocated_clause_input {db : Formula} {n fresh : Nat} {c : Clause}
    (le : n≤fresh) (bd : ∀ l∈c,l.index<n) (src : c∈db) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
      WellFormed fresh gs ∧ gs.length≤clauseInputGateCost n c ∧
      w.Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤clauseInputProofCost n c ∧ w.Proved out n (reduce (clauseFalse n c)) := by
  let g := clauseGates fresh c.reverse
  let mid := db++constraints fresh g
  have rbd : ∀ l∈c.reverse,l.index<fresh := fun l hl =>
    Nat.lt_of_lt_of_le (bd l (List.mem_reverse.mp hl)) le
  have gw := BooleanPolynomial.Calculus.Closure.clause_gates_wf rbd
  have source : Covered [c.reverse] mid := singleton_weaken
    (singleton_covered (List.mem_append_left _ src)) (fun l hl => List.mem_reverse.mpr hl)
  have defInc : ∀ f∈constraints fresh g,f∈mid := fun f hf => List.mem_append_right _ hf
  obtain ⟨ps,d1,ok,pl,pin⟩ := clause_falsity_zero rbd source defInc
  have gpast : clauseWire fresh c.reverse<fresh+g.length := by
    rw [clause_gates_end]
    omega
  obtain ⟨hs,w,hw,hl,ear,qs,out,done,ql,cov,eq⟩ :=
    allocated_clause_row (by omega : n≤fresh+g.length) bd gpast
      (fun f hf => run_subset ok f (defInc f hf))
  obtain ⟨ts,combined,checked,tl,inc⟩ := join_gate_runs ok done
  have d1Inc : ∀ f∈d1,f∈combined := fun f hf =>
    inc f (run_subset done f (List.mem_append_left _ hf))
  obtain ⟨us,final,complete,ul,zero⟩ := compose_pin (eq_symm (eq.extend inc)) (pin.extend d1Inc)
  refine ⟨g++hs,w,BooleanPolynomial.Calculus.Closure.wf_append gw hw,?_,?_,
    ts++us,final,?_,?_,⟨(cov.extend inc).extend (run_subset complete),zero⟩⟩
  · have gl : g.length=1+2*c.length := by
      rw [BooleanPolynomial.Calculus.Closure.clause_gates_length,List.length_reverse]
    rw [List.length_append,gl]
    unfold clauseInputGateCost
    omega
  · simpa only [List.length_append,Nat.add_assoc] using ear
  · rw [run_append,checked]
    exact complete
  · rw [List.length_append,tl]
    rw [List.length_reverse] at pl
    unfold clauseInputProofCost
    omega

end PvsNP.CNF.ResolutionProof
