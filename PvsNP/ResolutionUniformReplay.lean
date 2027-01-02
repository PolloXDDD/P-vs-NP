import PvsNP.ResolutionClauseSize

/-! Uniform bounds for the reverse proof transport. Non-tautological
suffixes are bounded by the accepted input row, while a tautological
input has a direct one-gate zero representation. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly clauseFalse constant)
open BooleanPolynomial.Calculus (reduce)
open DecisionSimplify (taut)
open PvsNP.CircuitCNF (constraints WellFormed)

theorem clause_cost_bound {n R : Nat} (cost : Clause→Nat)
    (stepCost : Literal→Clause→Nat) (B C : Nat)
    (base : cost []=B)
    (step : ∀ l c,cost (l::c)=cost c+stepCost l c)
    (bound : ∀ l c,(reduce (clauseFalse n c)).length≤R →
      (reduce (clauseFalse n (l::c))).length≤R → stepCost l c≤C)
    {c : Clause} (bd : ∀ k∈c,k.index<n) (ht : taut c=false)
    (r : (reduce (clauseFalse n c)).length≤R) :
    cost c≤B+C*c.length := by
  induction c with
  | nil =>
    rw [base,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact Nat.le_refl _
  | cons l cs ih =>
    have p := Nat.le_trans (clause_tail_reduced_length bd ht) r
    have old := ih (fun k hk => bd k (by simp [hk])) (not_taut_tail ht) p
    have next := bound l cs p r
    rw [step,List.length_cons,Nat.mul_succ,← Nat.add_assoc]
    exact Nat.add_le_add old next

theorem clause_row_uniform_gate {n R : Nat} {c : Clause}
    (bd : ∀ k∈c,k.index<n) (ht : taut c=false)
    (r : (reduce (clauseFalse n c)).length≤R) :
    clauseRowGateCost n c≤n+3+clauseStepUniformGate n R*c.length :=
  clause_cost_bound (clauseRowGateCost n) (clauseStepGateCost n)
    (n+3) (clauseStepUniformGate n R) rfl (fun _ _ => rfl)
    (fun _ _ p q => clause_step_uniform_gate p q) bd ht r

theorem clause_row_uniform_proof {n R : Nat} {c : Clause}
    (bd : ∀ k∈c,k.index<n) (ht : taut c=false)
    (r : (reduce (clauseFalse n c)).length≤R) :
    clauseRowProofCost n c≤localSteps 6 3+2*localSteps 2 2+clauseStepUniformProof n R*c.length :=
  clause_cost_bound (clauseRowProofCost n) (clauseStepProofCost n)
    (localSteps 6 3+2*localSteps 2 2) (clauseStepUniformProof n R) rfl (fun _ _ => rfl)
    (fun _ _ p q => clause_step_uniform_proof p q) bd ht r

def clauseUniformGate (n R K : Nat) : Nat :=
  1+2*K+n+3+clauseStepUniformGate n R*K

def clauseUniformProof (n R K : Nat) : Nat :=
  5*K+localSteps 6 3+2*localSteps 2 2+clauseStepUniformProof n R*K+localSteps 3 2

theorem input_gate_arithmetic {B C k K g : Nat} (hk : k≤K) (hg : g≤B+C*k) :
    1+2*k+g≤1+2*K+B+C*K := by
  have m := Nat.mul_le_mul_left C hk
  omega

theorem input_proof_arithmetic {B C D k K g : Nat} (hk : k≤K) (hg : g≤B+C*k) :
    5*k+g+D≤5*K+B+C*K+D := by
  have m := Nat.mul_le_mul_left C hk
  omega

theorem allocated_clause_input_uniform {db : Formula} {n fresh R K : Nat} {c : Clause}
    (le : n≤fresh) (bd : ∀ l∈c,l.index<n) (src : c∈db)
    (r : (reduce (clauseFalse n c)).length≤R) (k : c.length≤K) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ w : RowWires,
      WellFormed fresh gs ∧ gs.length≤clauseUniformGate n R K ∧
      w.Earlier (fresh+gs.length) ∧
      ∃ ss out,run (db++constraints fresh gs) ss=some out ∧
        ss.length≤clauseUniformProof n R K ∧ w.Proved out n (reduce (clauseFalse n c)) := by
  cases ht : taut c with
  | true =>
    obtain ⟨gs,w,wf,len,ear,proved⟩ := allocated_taut_input le bd ht
    exact ⟨gs,w,wf,Nat.le_trans len (by unfold clauseUniformGate; omega),ear,
      [],db++constraints fresh gs,rfl,Nat.zero_le _,proved⟩
  | false =>
    obtain ⟨gs,w,wf,len,ear,ss,out,ok,sl,proved⟩ := allocated_clause_input le bd src
    have g := clause_row_uniform_gate bd ht r
    have h := clause_row_uniform_proof bd ht r
    refine ⟨gs,w,wf,Nat.le_trans len ?_,ear,ss,out,ok,Nat.le_trans sl ?_,proved⟩
    · change 1+2*c.length+clauseRowGateCost n c≤1+2*K+n+3+clauseStepUniformGate n R*K
      simpa only [Nat.add_assoc] using input_gate_arithmetic k g
    · change 5*c.length+clauseRowProofCost n c+localSteps 3 2≤
        5*K+localSteps 6 3+2*localSteps 2 2+clauseStepUniformProof n R*K+localSteps 3 2
      simpa only [Nat.add_assoc] using
        input_proof_arithmetic (D := localSteps 3 2) k h

theorem simulate_input_step_uniform {db f : Formula} {n d fresh i R K : Nat}
    {rows : List Poly} {wires : List RowWires} {c : Clause} {r : Poly}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (bd : BooleanPolynomial.Bounded n f) (source : ∀ c∈f,c∈db)
    (ref : f[i]?=some c)
    (rl : r.length≤R) (kl : c.length≤K)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.input i)=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧ gs.length≤clauseUniformGate n R K ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤clauseUniformProof n R K ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  have er := next_input_exact ref ok
  subst r
  have mem := List.mem_of_getElem? ref
  obtain ⟨gs,w,wf,len,ear,ss,out,check,bound,proved⟩ :=
    allocated_clause_input_uniform le (bd c mem) (source c mem) rl kl
  have inc : ∀ z∈db,z∈out := fun z hz => run_subset check z (List.mem_append_left _ hz)
  have prev := row_table_extend table inc (by omega : fresh≤fresh+gs.length)
  exact ⟨gs,ss,out,w,wf,len,check,bound,row_table_append prev
    (BooleanPolynomial.Calculus.fits_reduce (BooleanPolynomial.fits_clause_false n c)) proved ear⟩

def uniformFullGateCost (n R K : Nat) : Nat := clauseUniformGate n R K+derivedGateCost n R
def uniformFullProofCost (n R K : Nat) : Nat := clauseUniformProof n R K+derivedProofCost n R

theorem simulate_full_step_uniform {db f : Formula} {n d fresh R K : Nat}
    {rows : List Poly} {wires : List RowWires} {s : BooleanPolynomial.Calculus.Step} {r : Poly}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (bd : BooleanPolynomial.Bounded n f) (source : ∀ c∈f,c∈db)
    (bound : ∀ p∈rows,p.length≤R) (rb : r.length≤R)
    (kb : ∀ c∈f,c.length≤K)
    (ok : BooleanPolynomial.Calculus.next n d f rows s=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧ gs.length≤uniformFullGateCost n R K ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤uniformFullProofCost n R K ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  cases s with
  | input i =>
    cases ref : f[i]? with
    | none => simp [BooleanPolynomial.Calculus.next,BooleanPolynomial.Calculus.raw,ref] at ok
    | some c =>
      obtain ⟨gs,ss,out,w,wf,g,check,h,tab⟩ := simulate_input_step_uniform le table bd source ref rb (kb c (List.mem_of_getElem? ref)) ok
      exact ⟨gs,ss,out,w,wf,Nat.le_trans g (Nat.le_add_right _ _),
        check,Nat.le_trans h (Nat.le_add_right _ _),tab⟩
  | add i j =>
    obtain ⟨gs,ss,out,w,wf,g,check,h,tab⟩ :=
      simulate_derived_step le table bound (by trivial : DerivedOnly (.add i j)) ok
    exact ⟨gs,ss,out,w,wf,Nat.le_trans g (Nat.le_add_left _ _),
      check,Nat.le_trans h (Nat.le_add_left _ _),tab⟩
  | multiply j l =>
    obtain ⟨gs,ss,out,w,wf,g,check,h,tab⟩ :=
      simulate_derived_step le table bound (by trivial : DerivedOnly (.multiply j l)) ok
    exact ⟨gs,ss,out,w,wf,Nat.le_trans g (Nat.le_add_left _ _),
      check,Nat.le_trans h (Nat.le_add_left _ _),tab⟩

theorem simulate_full_replay_uniform {db f : Formula} {n d fresh R K : Nat}
    {rows result : List Poly} {wires : List RowWires} {src : List BooleanPolynomial.Calculus.Step}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (bd : BooleanPolynomial.Bounded n f) (source : ∀ c∈f,c∈db)
    (kb : ∀ c∈f,c.length≤K)
    (ok : BooleanPolynomial.Calculus.replay n d f src rows=some result)
    (bound : ∀ p∈result,p.length≤R) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out more,
      WellFormed fresh gs ∧ gs.length≤uniformFullGateCost n R K*src.length ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤uniformFullProofCost n R K*src.length ∧
      more.length=src.length ∧ RowTable out n (fresh+gs.length) result (wires++more) := by
  induction src generalizing db fresh rows wires with
  | nil =>
    have eq : rows=result := Option.some.inj ok
    subst result
    exact ⟨[],[],db,[],trivial,by simp,by simp [constraints,run],by simp,rfl,by simpa using table⟩
  | cons s src ih =>
    simp only [BooleanPolynomial.Calculus.replay] at ok
    cases e : BooleanPolynomial.Calculus.next n d f rows s with
    | none => simp [e] at ok
    | some r =>
      rw [e] at ok
      change BooleanPolynomial.Calculus.replay n d f src (rows++[r])=some result at ok
      have prior : ∀ p∈rows,p.length≤R :=
        fun p hp => bound p (polynomial_replay_keep ok p (List.mem_append_left _ hp))
      have rb : r.length≤R := bound r (polynomial_replay_keep ok r (List.mem_append_right _ (by simp)))
      obtain ⟨gs,ps,mid,w,wf,g,check,c,tab⟩ :=
        simulate_full_step_uniform le table bd source prior rb kb e
      have incSrc : ∀ z∈f,z∈mid := fun z hz =>
        run_subset check z (List.mem_append_left _ (source z hz))
      obtain ⟨hs,qs,out,more,hw,h,rest,k,ml,fin⟩ := ih (by omega) tab incSrc ok
      obtain ⟨ss,final,runok,sl,inc⟩ := join_gate_runs check rest
      have next : fresh+gs.length+hs.length=fresh+(gs++hs).length := by
        rw [List.length_append,Nat.add_assoc]
      have finalTable := row_table_extend fin inc (Nat.le_of_eq next)
      refine ⟨gs++hs,ss,final,w::more,BooleanPolynomial.Calculus.Closure.wf_append wf hw,?_,
        runok,?_,?_,?_⟩
      · rw [List.length_append,List.length_cons,Nat.mul_succ]
        omega
      · rw [sl,List.length_cons,Nat.mul_succ]
        omega
      · simp [ml]
      · simpa only [List.append_assoc,List.singleton_append] using finalTable

/-- Complete proof transport from a successful actual source
refutation, with all gates declared as a single ordered extension
and an actual empty clause in the numbered resolution database.
The input costs now charge only accepted explicit rows and source clause lengths. -/
theorem full_resolution_refutation_uniform {f : Formula} {n d R K : Nat}
    {src : List BooleanPolynomial.Calculus.Step} {result : List Poly}
    (bd : BooleanPolynomial.Bounded n f)
    (kb : ∀ c∈f,c.length≤K)
    (ok : BooleanPolynomial.Calculus.replay n d f src []=some result)
    (bound : ∀ p∈result,p.length≤R) (one : constant n 1∈result) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out,
      WellFormed n gs ∧ gs.length≤uniformFullGateCost n R K*src.length ∧
      run (f++constraints n gs) ss=some out ∧
      ss.length≤uniformFullProofCost n R K*src.length+localSteps 6 3+1 ∧ []∈out := by
  obtain ⟨gs,ps,mid,more,wf,len,check,pl,_,tab⟩ :=
    simulate_full_replay_uniform (fresh := n) (Nat.le_refl n) (empty_row_table f n n)
      bd (fun _ h => h) kb ok bound
  obtain ⟨qs,out,done,ql,empty⟩ := table_constant_refutation tab one
  refine ⟨gs,ps++qs,out,wf,len,?_,?_,empty⟩
  · rw [run_append,check]
    exact done
  · rw [List.length_append]
    omega

end PvsNP.CNF.ResolutionProof
