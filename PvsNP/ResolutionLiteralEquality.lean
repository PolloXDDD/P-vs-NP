import PvsNP.ResolutionClauseCoefficient
import PvsNP.ResolutionClauseInput

/-! The two literal signs share a concrete product interface.
An existing clause-falsity gate can be compared to the actual
variable or inverter used by the polynomial product. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly mul literalFalse clauseFalse)
open BooleanPolynomial.Calculus (reduce fits_reduce)
open BooleanPolynomial.Calculus.Closure (literalGate)
open PvsNP.CircuitCNF (constraints gateFormula WellFormed)

def LiteralWire (db : Formula) (l : Literal) (t : Nat) : Prop :=
  if l.positive then GateRows db t (.unary l.index Bool.not) else t=l.index

theorem LiteralWire.extend {db out : Formula} {l : Literal} {t : Nat}
    (h : LiteralWire db l t) (inc : ∀ c∈db,c∈out) : LiteralWire out l t := by
  cases l with
  | mk i b =>
    cases b
    · exact h
    · exact GateRows.extend h inc

def literalEqualityGateCost (n : Nat) (l : Literal) (p : Poly) : Nat :=
  let r := reduce (mul p (literalFalse n l))
  if l.positive then complementEqualityGateCost n p.length r.length
  else variableEqualityGateCost n p.length r.length

def literalEqualityProofCost (n : Nat) (l : Literal) (p : Poly) : Nat :=
  let r := reduce (mul p (literalFalse n l))
  if l.positive then complementEqualityProofCost n p.length r.length
  else variableEqualityProofCost n p.length r.length

theorem allocated_literal_equality {db : Formula} {n fresh : Nat} {l : Literal} {p : Poly} {a : RowWires}
    (le : n≤fresh) (lt : l.index<n) (fit : BooleanPolynomial.Fits n p)
    (old : a.Covered db n p) (earlier : a.Earlier fresh) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires, ∃ t z : Nat,
      WellFormed fresh gs ∧ gs.length≤literalEqualityGateCost n l p ∧
      w.Earlier (fresh+gs.length) ∧ t<fresh+gs.length ∧ z<fresh+gs.length ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤literalEqualityProofCost n l p ∧
        w.Covered out n (reduce (mul p (literalFalse n l))) ∧
        LiteralWire out l t ∧ GateRows out z (andGate a.output t) ∧ WireEq out w.output z := by
  cases l with
  | mk i b =>
    change i<n at lt
    cases b
    · obtain ⟨gs,w,z,wf,len,ear,past,ss,out,ok,sl,cov,g,eq⟩ :=
        allocated_variable_equality le lt fit old earlier
      exact ⟨gs,w,i,z,wf,len,ear,by omega,past,ss,out,ok,sl,cov,rfl,g,eq⟩
    · obtain ⟨gs,w,t,z,wf,len,ear,tp,zp,ss,out,ok,sl,cov,ng,g,eq⟩ :=
        allocated_complement_equality le lt fit old earlier
      exact ⟨gs,w,t,z,wf,len,ear,tp,zp,ss,out,ok,sl,cov,ng,g,eq⟩

theorem negative_literal_gate (i : Nat) :
    literalGate ⟨i,false⟩=.unary i (fun b => b) := by
  unfold literalGate
  congr 1
  funext b
  cases b <;> rfl

theorem positive_literal_gate (i : Nat) :
    literalGate ⟨i,true⟩=.unary i Bool.not := by
  unfold literalGate
  congr 1
  funext b
  cases b <;> rfl

theorem identityGateEquality {db : Formula} {i t : Nat}
    (g : GateRows db t (.unary i (fun b => b))) : WireEq db i t := by
  by_cases h : i=t
  · subst t
    exact eq_refl _ _
  · have cov : LiveCovered (wireEqual i t) db := by
      intro c hc
      apply g c
      obtain ⟨mem,nt⟩ := List.mem_filter.mp hc
      apply List.mem_filter.mpr
      refine ⟨?_,nt⟩
      simpa [gateFormula,wireEqual,wireClause,or_comm] using mem
    unfold LiveCovered at cov
    rw [live_equal_exact] at cov
    exact cov

def literalWireCost : Nat := 2*localSteps 6 4

theorem compare_literal_wire {db : Formula} {l : Literal} {a b : Nat}
    (direct : LiteralWire db l a) (actual : GateRows db b (literalGate l)) :
    EqProof db a b literalWireCost := by
  cases l with
  | mk i s =>
    cases s
    · have h : a=i := direct
      subst a
      rw [negative_literal_gate] at actual
      exact ⟨[],db,rfl,by simp,identityGateEquality actual⟩
    · rw [positive_literal_gate] at actual
      exact compose_unary Bool.not direct actual (eq_refl db i)

/-- Turn an actual literal multiplication into the precise source
clause polynomial for one more literal. Compare its actual AND
to the pre-existing clause circuit, not to a fictitious gate. -/
def clauseStepGateCost (n : Nat) (l : Literal) (c : Clause) : Nat :=
  let p := reduce (clauseFalse n c)
  let q := reduce (mul p (literalFalse n l))
  let r := reduce (clauseFalse n (l::c))
  literalEqualityGateCost n l p+reduceRowGateCost n q.length r.length

def clauseStepProofCost (n : Nat) (l : Literal) (c : Clause) : Nat :=
  let p := reduce (clauseFalse n c)
  let q := reduce (mul p (literalFalse n l))
  let r := reduce (clauseFalse n (l::c))
  literalEqualityProofCost n l p+polynomialCompareCost n q.length r.length+
    literalWireCost+binaryRuleCost+2*transCost

theorem allocated_clause_step {db : Formula} {n fresh u t z : Nat} {l : Literal} {c : Clause} {a : RowWires}
    (le : n≤fresh) (lt : l.index<n)
    (old : a.Covered db n (reduce (clauseFalse n c))) (earlier : a.Earlier fresh)
    (acc : WireEq db a.output u)
    (lit : GateRows db t (literalGate l)) (join : GateRows db z (andGate u t)) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
      WellFormed fresh gs ∧ gs.length≤clauseStepGateCost n l c ∧
      w.Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤clauseStepProofCost n l c ∧
        w.Covered out n (reduce (clauseFalse n (l::c))) ∧ WireEq out w.output z := by
  let p := reduce (clauseFalse n c)
  let q := reduce (mul p (literalFalse n l))
  let r := reduce (clauseFalse n (l::c))
  have fit := fits_reduce (BooleanPolynomial.fits_clause_false n c)
  obtain ⟨gs,b,v,o,wf,len,past,_,_,ps,mid,ok,pl,cov,lv,prod,eq⟩ :=
    allocated_literal_equality le lt fit old earlier
  have next : n≤fresh+gs.length := by omega
  obtain ⟨hs,hw,hl,wp,qs,out,done,ql,wc,rel⟩ :=
    allocated_row_target_equality (r := r) next (fits_reduce (BooleanPolynomial.fits_clause_false n (l::c)))
      (fun key => (clause_product_word n l c key).symm) cov past
  obtain ⟨ts,combined,checked,tl,inc⟩ := join_gate_runs ok done
  have midInc : ∀ f∈mid,f∈combined := fun f hf =>
    inc f (run_subset done f (List.mem_append_left _ hf))
  have oldInc : ∀ f∈db,f∈combined := fun f hf =>
    midInc f (run_subset ok f (List.mem_append_left _ hf))
  have lw := compare_literal_wire (lv.extend midInc) (lit.extend oldInc)
  obtain ⟨ls,d1,lk,ll,leq⟩ := lw
  have inc1 := run_subset lk
  obtain ⟨ms,d2,mk,ml,meq⟩ := compose_binary (· && ·)
    ((prod.extend midInc).extend inc1) ((join.extend oldInc).extend inc1)
    ((acc.extend oldInc).extend inc1) leq
  have inc2 := run_subset mk
  have eq1 := (eq.extend midInc).extend (fun f hf => inc2 f (inc1 f hf))
  have eq2 := (rel.extend inc).extend (fun f hf => inc2 f (inc1 f hf))
  have h1 : EqProof d2 (allocatedRow (fresh+gs.length) r).output b.output 0 :=
    ⟨[],d2,rfl,by simp,eq_symm eq2⟩
  have h2 : EqProof d2 b.output o 0 := ⟨[],d2,rfl,by simp,eq1⟩
  have h3 : EqProof d2 o z 0 := ⟨[],d2,rfl,by simp,meq⟩
  obtain ⟨us,final,uk,ul,ueq⟩ := eq_proof_trans (eq_proof_trans h1 h2) h3
  refine ⟨gs++hs,allocatedRow (fresh+gs.length) r,BooleanPolynomial.Calculus.Closure.wf_append wf hw,
    ?_,?_,ts++ls++ms++us,final,?_,?_,?_,ueq⟩
  · rw [List.length_append]
    change gs.length+hs.length≤literalEqualityGateCost n l p+reduceRowGateCost n q.length r.length
    change hs.length≤reduceRowGateCost n q.length r.length at hl
    exact Nat.add_le_add len hl
  · simpa only [List.length_append,Nat.add_assoc] using wp
  · simp only [run_append,checked,Option.bind_some,lk,mk,uk]
  · simp only [List.length_append,tl] 
    change ps.length+qs.length+ls.length+ms.length+us.length≤
      literalEqualityProofCost n l p+polynomialCompareCost n q.length r.length+
      literalWireCost+binaryRuleCost+2*transCost
    change qs.length≤polynomialCompareCost n q.length r.length at ql
    change ps.length≤literalEqualityProofCost n l p at pl
    omega
  · exact ((wc.extend inc).extend (fun f hf => inc2 f (inc1 f hf))).extend (run_subset uk)

end PvsNP.CNF.ResolutionProof
