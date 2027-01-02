import PvsNP.ResolutionSumEquality
import PvsNP.ResolutionComplementWord

/-! Equality for multiplication by a complemented variable, even
when the source row is nonzero. The direct complement gate and
the actual polynomial row are related by checked resolution. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open BooleanPolynomial.Calculus (reduce fits_reduce)
open PvsNP.CircuitCNF (gateFormula constraints WellFormed)

def complementEqualityGadget : List PvsNP.CircuitCNF.Gate :=
  [andGate 0 1,.unary 1 Bool.not,andGate 0 4,xorGate 0 2]

def complementEqualityPremises : Formula :=
  constraints 3 complementEqualityGadget++wireEqual 2 3

theorem complement_equality_bounded : BooleanPolynomial.Bounded 7 complementEqualityPremises := by
  intro c hc l hl
  simp [complementEqualityPremises,complementEqualityGadget,constraints,andGate,xorGate,gateFormula,
    wireEqual,wireClause] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp at hl <;> rcases hl with rfl|rfl|rfl <;> decide

theorem complement_equality_entails (a : Nat→Bool)
    (h : Residual.satisfies a complementEqualityPremises) : a 6=a 5 := by
  obtain ⟨g,e⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  have eq := (wire_equal_model a 2 3).mp e
  have fixed := PvsNP.CircuitCNF.model_run 3 a complementEqualityGadget g
  have third := congrFun fixed 3
  simp [complementEqualityGadget,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,andGate,xorGate,
    PvsNP.CircuitCNF.Gate.eval] at third
  have same : PvsNP.CircuitCNF.run 3 a complementEqualityGadget 6=
      PvsNP.CircuitCNF.run 3 a complementEqualityGadget 5 := by
    simp [complementEqualityGadget,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,andGate,xorGate,
      PvsNP.CircuitCNF.Gate.eval]
    rw [eq,← third]
    cases a 0 <;> cases a 1 <;> rfl
  rw [fixed] at same
  exact same

def complementLocalCost : Nat := 2*localSteps 16 7

theorem compose_complement_equality {db : Formula} {a x b v t z s : Nat}
    (eq : WireEq db b v)
    (prod : GateRows db v (andGate a x))
    (neg : GateRows db t (.unary x Bool.not))
    (direct : GateRows db z (andGate a t))
    (sum : GateRows db s (xorGate a b)) : EqProof db s z complementLocalCost := by
  let r := localMap [a,x,b,v,t,z,s]
  have cov : LiveCovered (rename r complementEqualityPremises) db := by
    change LiveCovered ((gateFormula v (andGate a x)++(gateFormula t (.unary x Bool.not)++
      (gateFormula z (andGate a t)++gateFormula s (xorGate a b))))++wireEqual b v) db
    exact live_append.mpr ⟨live_append.mpr ⟨prod,live_append.mpr ⟨neg,live_append.mpr
      ⟨direct,sum⟩⟩⟩,eq_live eq⟩
  exact live_alias_equality complement_equality_bounded (by decide : complementEqualityPremises.length≤16)
    cov complement_equality_entails

def complementDirectGates (start a i : Nat) : List PvsNP.CircuitCNF.Gate :=
  [.unary i Bool.not,andGate a start]

def complementEqualityGateCost (n r s : Nat) : Nat :=
  rawVarGateCost n r+sumEqualityGateCost n r r s+2

def complementEqualityProofCost (n r s : Nat) : Nat :=
  rawVarEqualityCost n r+sumEqualityProofCost n r r s+complementLocalCost+transCost

/-- The target is exactly the actual reduced complement product.
The final two fresh gates are NOT of the original variable and
AND of the original row output with that NOT. -/
theorem allocated_complement_equality {db : Formula} {n i fresh : Nat} {p : Poly} {a : RowWires}
    (le : n≤fresh) (lt : i<n) (fit : BooleanPolynomial.Fits n p)
    (old : a.Covered db n p) (earlier : a.Earlier fresh) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires, ∃ t z : Nat,
      WellFormed fresh gs ∧
      gs.length≤complementEqualityGateCost n p.length (reduce (rawComplementProduct n i p)).length ∧
      w.Earlier (fresh+gs.length) ∧ t<fresh+gs.length ∧ z<fresh+gs.length ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤complementEqualityProofCost n p.length (reduce (rawComplementProduct n i p)).length ∧
        w.Covered out n (reduce (rawComplementProduct n i p)) ∧
        GateRows out t (.unary i Bool.not) ∧ GateRows out z (andGate a.output t) ∧
        WireEq out w.output z := by
  obtain ⟨extra,wf,len,ear,ps,mid,ok,pl,rawCov,prod,eq⟩ :=
    allocated_raw_variable_equality le lt fit old earlier
  let base := variableRawBase n fresh i a p++extra
  let next := fresh+base.length
  let raw := rawVarProduct n i p
  let b := variableRawResult n fresh i a p
  let r := reduce (rawComplementProduct n i p)
  have nextLe : fresh≤next := by unfold next; omega
  have oldInc : ∀ c∈db,c∈mid := fun c hc => run_subset ok c (List.mem_append_left _ hc)
  have rfit : BooleanPolynomial.Fits n r := fits_reduce (raw_complement_fits fit)
  obtain ⟨tailG,tw,tl,te,_,qs,out,check,ql,cov,sum,relation⟩ :=
    allocated_sum_equality (start := next) (Nat.le_trans le nextLe) rfit
      (complement_word fit) (old.extend oldInc) rawCov (earlier.mono nextLe) ear
  let hs := sumEqualityBase next a b r++tailG
  let result := sumTargetResult next a b r
  obtain ⟨ts,combined,runok,sl,inc⟩ := join_gate_runs ok check
  let merged := base++hs
  let last := fresh+merged.length
  let direct := complementDirectGates last a.output i
  let full := (db++constraints fresh merged)++constraints last direct
  obtain ⟨us,final,_,done,ul,finInc⟩ := embed_run_exact
    (fun c hc => List.mem_append_left (constraints last direct) hc) runok
  have outInc : ∀ c∈out,c∈final := fun c hc => finInc c (inc c hc)
  have midInc : ∀ c∈mid,c∈final := fun c hc =>
    outInc c (run_subset check c (List.mem_append_left _ hc))
  have directInc : ∀ c∈constraints last direct,c∈final := fun c hc =>
    run_subset done c (List.mem_append_right _ hc)
  have neg : GateRows final last (.unary i Bool.not) :=
    actual_gate_rows (j := 0) (gs := direct) rfl directInc
  have and : GateRows final (last+1) (andGate a.output last) :=
    actual_gate_rows (j := 1) (gs := direct) rfl directInc
  have comp := compose_complement_equality (eq.extend midInc) (prod.extend midInc)
    neg and (sum.extend outInc)
  have e : EqProof final result.output (sumDirectWire next a b r) 0 :=
    ⟨[],final,rfl,by simp,relation.extend outInc⟩
  obtain ⟨vs,finished,completed,vl,wrel⟩ := eq_proof_trans e comp
  have fin := run_subset completed
  have rawLen : raw.length=p.length := raw_var_length n i p
  change hs.length≤sumEqualityGateCost n p.length raw.length r.length at tl
  change qs.length≤sumEqualityProofCost n p.length raw.length r.length at ql
  rw [rawLen] at tl ql
  have oldPast := earlier.1
  have lastLe : fresh≤last := by unfold last; omega
  have dw : WellFormed last direct := by
    change i<last ∧ (a.output<last+1 ∧ last<last+1) ∧ True
    exact ⟨by omega,⟨⟨by omega,by omega⟩,trivial⟩⟩
  have dlen : direct.length=2 := rfl
  have mw : WellFormed fresh merged := BooleanPolynomial.Calculus.Closure.wf_append wf tw
  refine ⟨merged++direct,result,last,last+1,BooleanPolynomial.Calculus.Closure.wf_append mw dw,
    ?_,?_,?_,?_,us++vs,finished,?_,?_,(cov.extend outInc).extend fin,neg.extend fin,and.extend fin,wrel⟩
  · change base.length≤rawVarGateCost n p.length at len
    change (merged++direct).length≤_
    unfold merged
    simp only [List.length_append]
    change base.length+hs.length+direct.length≤complementEqualityGateCost n p.length r.length
    unfold complementEqualityGateCost
    omega
  · apply te.mono
    change next+hs.length≤fresh+(merged++direct).length
    unfold next merged
    simp only [List.length_append]
    omega
  · change last<fresh+(merged++direct).length
    rw [List.length_append,dlen]
    unfold last
    omega
  · change last+1<fresh+(merged++direct).length
    rw [List.length_append,dlen]
    unfold last
    omega
  · change run (db++constraints fresh (merged++direct)) (us++vs)=some finished
    rw [ExtendedResolution.constraints_append,← List.append_assoc,run_append]
    rw [done]
    exact completed
  · rw [List.length_append,ul,sl]
    change ps.length+qs.length+vs.length≤complementEqualityProofCost n p.length r.length
    unfold complementEqualityProofCost
    omega

end PvsNP.CNF.ResolutionProof
