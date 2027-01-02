import PvsNP.ResolutionRowReductionZero

/-! Simulate an actual accepted multiplication by a variable, with
the real source reference and actual modulo-two reduction. The
complement-literal branch is a separate inference. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly literalFalse)
open BooleanPolynomial.Calculus (reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def variableGateCost (n r : Nat) : Nat :=
  rawVarGateCost n r+reduceRowGateCost n r r

def variableProofCost (n r : Nat) : Nat :=
  rawVarProofCost n r+reduceRowProofCost n r r

theorem reduce_row_gate_mono {n r s t : Nat} (h : s≤t) :
    reduceRowGateCost n r s≤reduceRowGateCost n r t := by
  have a := Nat.mul_le_mul_left (n+2) h
  have b := word_gate_bound_mono h
  unfold reduceRowGateCost
  omega

theorem reduce_row_proof_mono {n r s t : Nat} (h : s≤t) :
    reduceRowProofCost n r s≤reduceRowProofCost n r t := by
  have a := polynomial_compare_cost_mono (L := n) (Nat.le_refl r) h
  unfold reduceRowProofCost
  omega

/-- Whole variable-multiplication construction: derive zero of the
actual raw product, then derive zero of its actual reduced row.
All added gates can be declared before the numbered proof, with
exact chronological re-embedding of the two checked runs. -/
theorem allocated_variable_product {db : Formula} {n i fresh : Nat} {p : Poly} {a : RowWires}
    (le : n≤fresh) (lt : i<n) (fit : BooleanPolynomial.Fits n p)
    (old : a.Proved db n p) (earlier : a.Earlier fresh) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
      WellFormed fresh gs ∧ gs.length≤variableGateCost n p.length ∧
      w.Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤variableProofCost n p.length ∧
        w.Proved out n (reduce (rawVarProduct n i p)) := by
  obtain ⟨extra,wf,len,ear,ps,mid,ok,pl,rawProved⟩ :=
    allocated_raw_variable_product le lt fit old earlier
  let base := variableRawBase n fresh i a p++extra
  let next := fresh+base.length
  let raw := rawVarProduct n i p
  let result := allocatedRow next (reduce raw)
  have nextLe : n≤next := by unfold next; omega
  obtain ⟨hs,hw,hl,he,qs,out,check,ql,proved⟩ :=
    allocated_reduce_zero nextLe (raw_var_fits fit) rawProved ear
  obtain ⟨ss,final,runok,sl,inc⟩ := join_gate_runs ok check
  have eq : next+hs.length=fresh+(base++hs).length := by
    simp [next,base,List.length_append,Nat.add_assoc]
  have rawLen : raw.length=p.length := raw_var_length n i p
  have reducedLen : (reduce raw).length≤raw.length :=
    BooleanPolynomial.Calculus.Closure.reduction_length_le _
  have gl := Nat.le_trans hl (reduce_row_gate_mono reducedLen)
  have ql' := Nat.le_trans ql (reduce_row_proof_mono reducedLen)
  change hs.length≤reduceRowGateCost n raw.length raw.length at gl
  change qs.length≤reduceRowProofCost n raw.length raw.length at ql'
  rw [rawLen] at gl ql'
  refine ⟨base++hs,result,BooleanPolynomial.Calculus.Closure.wf_append wf hw,?_,?_,ss,final,runok,?_,
    proved.extend inc⟩
  · rw [List.length_append]
    unfold variableGateCost
    change base.length≤rawVarGateCost n p.length at len
    omega
  · rw [← eq]
    exact he
  · unfold variableProofCost
    omega

theorem next_multiply_variable_exact {n d j : Nat} {f : Formula} {rows : List Poly}
    {p r : Poly} {l : Literal}
    (ref : rows[j]?=some p) (negative : l.positive=false)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.multiply j l)=some r) :
    l.index<n ∧ r=reduce (rawVarProduct n l.index p) := by
  unfold BooleanPolynomial.Calculus.next at ok
  by_cases lt : l.index<n
  · have e : BooleanPolynomial.Calculus.raw n d f rows (.multiply j l)=
        some (BooleanPolynomial.mul p (literalFalse n l)) := by
      simp [BooleanPolynomial.Calculus.raw,ref,lt]
    rw [e] at ok
    change (if BooleanPolynomial.Calculus.degreeOK n d
      (reduce (BooleanPolynomial.mul p (literalFalse n l))) then
      some (reduce (BooleanPolynomial.mul p (literalFalse n l))) else none)=some r at ok
    rw [literalFalse,negative] at ok
    change (if BooleanPolynomial.Calculus.degreeOK n d (reduce (rawVarProduct n l.index p)) then
      some (reduce (rawVarProduct n l.index p)) else none)=some r at ok
    split at ok
    · exact ⟨lt,(Option.some.inj ok).symm⟩
    · contradiction
  · have e : BooleanPolynomial.Calculus.raw n d f rows (.multiply j l)=none := by
      simp [BooleanPolynomial.Calculus.raw,ref,lt]
    rw [e] at ok
    contradiction

/-- The source calculus stores the falsity polynomial of a literal:
a negative literal's falsity is the variable itself. The actual
successful source instruction and row lookup determine the result.
The checked circuit table is extended at that same row index. -/
theorem simulate_variable_step {db f : Formula} {n d fresh j : Nat}
    {rows : List Poly} {wires : List RowWires} {p r : Poly} {l : Literal}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (ref : rows[j]?=some p) (negative : l.positive=false)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.multiply j l)=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧ gs.length≤variableGateCost n p.length ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤variableProofCost n p.length ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  obtain ⟨lt,er⟩ := next_multiply_variable_exact ref negative ok
  subst r
  obtain ⟨a,_,fit,proved,past⟩ := table.2 j p ref
  obtain ⟨gs,w,wf,len,earlier,ss,out,check,count,result⟩ :=
    allocated_variable_product le lt fit proved past
  have inc : ∀ c∈db,c∈out := fun c hc => run_subset check c (List.mem_append_left _ hc)
  have prev := row_table_extend table inc (by omega : fresh≤fresh+gs.length)
  exact ⟨gs,ss,out,w,wf,len,check,count,row_table_append prev
    (BooleanPolynomial.Calculus.fits_reduce (raw_var_fits fit)) result earlier⟩

end PvsNP.CNF.ResolutionProof
