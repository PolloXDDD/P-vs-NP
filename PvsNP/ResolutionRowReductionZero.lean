import PvsNP.ResolutionVariableRawProduct

/-! Reduce any already proved explicit row by allocating a new
canonical row and transporting its old zero unit. Also compose
successive extension/proof stages in one chronological database. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open BooleanPolynomial.Calculus (reduce fits_reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

def reduceRowGateCost (n r s : Nat) : Nat :=
  (n+2)*s+1+wordGateBound r+wordGateBound s

def reduceRowProofCost (n r s : Nat) : Nat :=
  polynomialCompareCost n r s+localSteps 3 2

theorem allocated_reduce_zero {db : Formula} {n fresh : Nat} {p : Poly} {a : RowWires}
    (le : n≤fresh) (fit : BooleanPolynomial.Fits n p)
    (old : a.Proved db n p) (earlier : a.Earlier fresh) :
    ∃ gs : List PvsNP.CircuitCNF.Gate,WellFormed fresh gs ∧
      gs.length≤reduceRowGateCost n p.length (reduce p).length ∧
      (allocatedRow fresh (reduce p)).Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤reduceRowProofCost n p.length (reduce p).length ∧
        (allocatedRow fresh (reduce p)).Proved out n (reduce p) := by
  let r := reduce p
  let result := allocatedRow fresh r
  let base := rowGates fresh r
  let next := fresh+base.length
  let mid := db++constraints fresh base
  let ms := a.plans++result.plans
  have oldInc : ∀ c∈db,c∈mid := fun c hc => List.mem_append_left _ hc
  have rowInc : ∀ c∈constraints fresh base,c∈mid := fun c hc => List.mem_append_right _ hc
  have old' := old.extend oldInc
  have resultFit : BooleanPolynomial.Fits n r := fits_reduce fit
  have target : result.Covered mid n r := allocated_row_covered resultFit rowInc
  have valid : ∀ m∈ms,m.Valid mid n := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · exact old'.1.2.1 m h
    · exact target.2.1 m h
  have past : result.Earlier next := allocated_row_earlier fresh r
  have refs : ∀ m∈ms,m.output<next := by
    intro m hm
    rcases List.mem_append.mp hm with h|h
    · exact Nat.lt_of_lt_of_le (earlier.2 m h) (by unfold next; omega)
    · exact past.2 m h
  obtain ⟨extra,ew,el,eq⟩ := allocated_reduce_comparison (start := next) valid
    (fun m hm => List.mem_append_left result.plans hm)
    (fun m hm => List.mem_append_right a.plans hm) refs old'.1.2.2 target.2.2 old'.1.1 target.1
  let full := mid++constraints next extra
  have midInc : ∀ c∈mid,c∈full := fun c hc => List.mem_append_left _ hc
  obtain ⟨ss,out,ok,count,pin⟩ := eq_proof_pin (eq_proof_symm eq) (old'.2.extend midInc)
  have targetFinal := target.extend (fun c hc => run_subset ok c (midInc c hc))
  refine ⟨base++extra,BooleanPolynomial.Calculus.Closure.wf_append (row_gates_wf le resultFit) ew,
    ?_,?_,ss,out,?_,count,⟨targetFinal,pin⟩⟩
  · have g := row_gates_length (start := fresh) resultFit
    change base.length≤(n+2)*(reduce p).length+1 at g
    rw [List.length_append]
    unfold reduceRowGateCost
    omega
  · apply past.mono
    change fresh+base.length≤fresh+(base++extra).length
    rw [List.length_append]
    omega
  · change run (db++constraints fresh (base++extra)) ss=some out
    rw [ExtendedResolution.constraints_append,← List.append_assoc]
    exact ok

/-- If stage two starts from the checked output of stage one plus
new definitions, both extension blocks may be declared up front.
Embed each genuine numbered run into the resulting database in
chronological order. The number of instructions is preserved and
the final database covers every row of the original second stage. -/
theorem join_extension_runs {db ea eb mid out : Formula} {ps qs : List Step}
    (first : run (db++ea) ps=some mid) (second : run (mid++eb) qs=some out) :
    ∃ ss final,run ((db++ea)++eb) ss=some final ∧
      ss.length=ps.length+qs.length ∧ (∀ c∈out,c∈final) := by
  obtain ⟨pt,d1,_,k1,l1,s1⟩ := embed_run_exact
    (fun c hc => List.mem_append_left eb hc) first
  have new : ∀ c∈eb,c∈d1 := fun c hc => run_subset k1 c (List.mem_append_right _ hc)
  have all : ∀ c∈mid++eb,c∈d1 := by
    intro c hc
    exact (List.mem_append.mp hc).elim (s1 c) (new c)
  obtain ⟨qt,final,_,k2,l2,s2⟩ := embed_run_exact all second
  refine ⟨pt++qt,final,?_,?_,s2⟩
  · rw [run_append,k1]
    exact k2
  · rw [List.length_append,l1,l2]

theorem join_gate_runs {db mid out : Formula} {fresh : Nat}
    {gs hs : List PvsNP.CircuitCNF.Gate} {ps qs : List Step}
    (first : run (db++constraints fresh gs) ps=some mid)
    (second : run (mid++constraints (fresh+gs.length) hs) qs=some out) :
    ∃ ss final,run (db++constraints fresh (gs++hs)) ss=some final ∧
      ss.length=ps.length+qs.length ∧ (∀ c∈out,c∈final) := by
  obtain ⟨ss,final,ok,len,inc⟩ := join_extension_runs first second
  exact ⟨ss,final,by simpa only [ExtendedResolution.constraints_append,List.append_assoc] using ok,len,inc⟩

end PvsNP.CNF.ResolutionProof
