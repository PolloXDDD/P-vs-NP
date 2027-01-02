import PvsNP.ResolutionComplementWord

/-! Full chronological simulation of the complement multiplier and
the unified multiplication instruction. The result is the actual
source reduce row, not a separately chosen equivalent polynomial. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly literalFalse)
open BooleanPolynomial.Calculus (reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def complementGateCost (n r : Nat) : Nat :=
  rawVarGateCost n r+addGateCost n (2*r) (2*r)

def complementProofCost (n r : Nat) : Nat :=
  rawVarProofCost n r+addProofCost n (2*r) (2*r)

/-- First derive the raw variable product. Then combine its zero
unit with the original row's zero unit and transport their
concatenation to the actual reduced complement product. All added
premises are fresh ordered gate clauses. -/
theorem allocated_complement_product {db : Formula} {n i fresh : Nat} {p : Poly} {a : RowWires}
    (le : n≤fresh) (lt : i<n) (fit : BooleanPolynomial.Fits n p)
    (old : a.Proved db n p) (earlier : a.Earlier fresh) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
      WellFormed fresh gs ∧ gs.length≤complementGateCost n p.length ∧
      w.Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤complementProofCost n p.length ∧
        w.Proved out n (reduce (rawComplementProduct n i p)) := by
  obtain ⟨extra,wf,len,ear,ps,mid,ok,pl,rawProved⟩ :=
    allocated_raw_variable_product le lt fit old earlier
  let base := variableRawBase n fresh i a p++extra
  let next := fresh+base.length
  let raw := rawVarProduct n i p
  let b := variableRawResult n fresh i a p
  let r := reduce (rawComplementProduct n i p)
  have nextLe : fresh≤next := by unfold next; omega
  have oldInc : ∀ c∈db,c∈mid := fun c hc => run_subset ok c (List.mem_append_left _ hc)
  have rfit : BooleanPolynomial.Fits n r :=
    BooleanPolynomial.Calculus.fits_reduce (raw_complement_fits fit)
  obtain ⟨tailG,tw,tl,te,qs,out,check,ql,proved⟩ :=
    allocated_sum_target (start := next) (Nat.le_trans le nextLe) rfit
      (complement_word fit) (old.extend oldInc) rawProved (earlier.mono nextLe) ear
  let hs := sumTargetBase next a b r++tailG
  let result := sumTargetResult next a b r
  have join := join_gate_runs ok check
  obtain ⟨ss,final,runok,sl,inc⟩ := join
  have eq : next+hs.length=fresh+(base++hs).length := by
    simp [next,base,List.length_append,Nat.add_assoc]
  have rawLen : raw.length=p.length := raw_var_length n i p
  have total : p.length+raw.length=2*p.length := by rw [rawLen]; omega
  have reducedLen : r.length≤2*p.length := by
    have h := BooleanPolynomial.Calculus.Closure.reduction_length_le (rawComplementProduct n i p)
    rwa [raw_complement_length] at h
  change hs.length≤addGateCost n (p.length+raw.length) r.length at tl
  change qs.length≤addProofCost n (p.length+raw.length) r.length at ql
  rw [total] at tl ql
  have gl := Nat.le_trans tl (add_gate_cost_mono (Nat.le_refl _) reducedLen)
  have ql' := Nat.le_trans ql (add_proof_cost_mono (Nat.le_refl _) reducedLen)
  refine ⟨base++hs,result,BooleanPolynomial.Calculus.Closure.wf_append wf tw,?_,?_,
    ss,final,runok,?_,proved.extend inc⟩
  · change base.length≤rawVarGateCost n p.length at len
    rw [List.length_append]
    unfold complementGateCost
    omega
  · rw [← eq]
    exact te
  · unfold complementProofCost
    omega

theorem next_multiply_complement_exact {n d j : Nat} {f : Formula} {rows : List Poly}
    {p r : Poly} {l : Literal}
    (ref : rows[j]?=some p) (positive : l.positive=true)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.multiply j l)=some r) :
    l.index<n ∧ r=reduce (rawComplementProduct n l.index p) := by
  unfold BooleanPolynomial.Calculus.next at ok
  by_cases lt : l.index<n
  · have e : BooleanPolynomial.Calculus.raw n d f rows (.multiply j l)=
        some (BooleanPolynomial.mul p (literalFalse n l)) := by
      simp [BooleanPolynomial.Calculus.raw,ref,lt]
    rw [e] at ok
    change (if BooleanPolynomial.Calculus.degreeOK n d
      (reduce (BooleanPolynomial.mul p (literalFalse n l))) then
      some (reduce (BooleanPolynomial.mul p (literalFalse n l))) else none)=some r at ok
    have lit : l=⟨l.index,true⟩ := by cases l; simp_all
    rw [lit] at ok
    change (if BooleanPolynomial.Calculus.degreeOK n d (reduce (rawComplementProduct n l.index p)) then
      some (reduce (rawComplementProduct n l.index p)) else none)=some r at ok
    split at ok
    · exact ⟨lt,(Option.some.inj ok).symm⟩
    · contradiction
  · have e : BooleanPolynomial.Calculus.raw n d f rows (.multiply j l)=none := by
      simp [BooleanPolynomial.Calculus.raw,ref,lt]
    rw [e] at ok
    contradiction

theorem simulate_complement_step {db f : Formula} {n d fresh j : Nat}
    {rows : List Poly} {wires : List RowWires} {p r : Poly} {l : Literal}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (ref : rows[j]?=some p) (positive : l.positive=true)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.multiply j l)=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧ gs.length≤complementGateCost n p.length ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤complementProofCost n p.length ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  obtain ⟨lt,er⟩ := next_multiply_complement_exact ref positive ok
  subst r
  obtain ⟨a,_,fit,proved,past⟩ := table.2 j p ref
  obtain ⟨gs,w,wf,len,earlier,ss,out,check,count,result⟩ :=
    allocated_complement_product le lt fit proved past
  have inc : ∀ c∈db,c∈out := fun c hc => run_subset check c (List.mem_append_left _ hc)
  have prev := row_table_extend table inc (by omega : fresh≤fresh+gs.length)
  exact ⟨gs,ss,out,w,wf,len,check,count,row_table_append prev
    (BooleanPolynomial.Calculus.fits_reduce (raw_complement_fits fit)) result earlier⟩

def multiplyGateCost (n r : Nat) : Nat := variableGateCost n r+complementGateCost n r
def multiplyProofCost (n r : Nat) : Nat := variableProofCost n r+complementProofCost n r

/-- Both signs of the actual multiplication instruction are now
simulated, with a single bound independent of the literal sign. -/
theorem simulate_multiply_step {db f : Formula} {n d fresh j : Nat}
    {rows : List Poly} {wires : List RowWires} {p r : Poly} {l : Literal}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (ref : rows[j]?=some p)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.multiply j l)=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧ gs.length≤multiplyGateCost n p.length ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤multiplyProofCost n p.length ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  cases sign : l.positive with
  | false =>
    obtain ⟨gs,ss,out,w,wf,len,check,count,tab⟩ :=
      simulate_variable_step le table ref sign ok
    exact ⟨gs,ss,out,w,wf,Nat.le_trans len (Nat.le_add_right _ _),check,
      Nat.le_trans count (Nat.le_add_right _ _),tab⟩
  | true =>
    obtain ⟨gs,ss,out,w,wf,len,check,count,tab⟩ :=
      simulate_complement_step le table ref sign ok
    exact ⟨gs,ss,out,w,wf,Nat.le_trans len (Nat.le_add_left _ _),check,
      Nat.le_trans count (Nat.le_add_left _ _),tab⟩

end PvsNP.CNF.ResolutionProof
