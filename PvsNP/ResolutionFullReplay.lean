import PvsNP.ResolutionClauseRow

/-! The complete actual chronological source replay, including
input instructions. The costs explicitly include intermediate
clause polynomial rows, not merely compressed source instructions. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly clauseFalse constant)
open BooleanPolynomial.Calculus (reduce)
open PvsNP.CircuitCNF (constraints WellFormed)

theorem next_input_exact {n d i : Nat} {f : Formula} {rows : List Poly} {c : Clause} {r : Poly}
    (ref : f[i]?=some c)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.input i)=some r) :
    r=reduce (clauseFalse n c) := by
  by_cases h : (InterfaceTable.clauseScope c).length≤d
  · have e : BooleanPolynomial.Calculus.raw n d f rows (.input i)=some (clauseFalse n c) := by
      simp [BooleanPolynomial.Calculus.raw,ref,h]
    unfold BooleanPolynomial.Calculus.next at ok
    rw [e] at ok
    change (if BooleanPolynomial.Calculus.degreeOK n d (reduce (clauseFalse n c)) then
      some (reduce (clauseFalse n c)) else none)=some r at ok
    split at ok
    · exact (Option.some.inj ok).symm
    · contradiction
  · have e : BooleanPolynomial.Calculus.raw n d f rows (.input i)=none := by
      simp [BooleanPolynomial.Calculus.raw,ref,h]
    unfold BooleanPolynomial.Calculus.next at ok
    rw [e] at ok
    contradiction

theorem simulate_input_step {db f : Formula} {n d fresh i : Nat}
    {rows : List Poly} {wires : List RowWires} {c : Clause} {r : Poly}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (bd : BooleanPolynomial.Bounded n f) (source : ∀ c∈f,c∈db)
    (ref : f[i]?=some c)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.input i)=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧ gs.length≤clauseInputGateCost n c ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤clauseInputProofCost n c ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  have er := next_input_exact ref ok
  subst r
  have mem := List.mem_of_getElem? ref
  obtain ⟨gs,w,wf,len,ear,ss,out,check,bound,proved⟩ :=
    allocated_clause_input le (bd c mem) (source c mem)
  have inc : ∀ z∈db,z∈out := fun z hz => run_subset check z (List.mem_append_left _ hz)
  have prev := row_table_extend table inc (by omega : fresh≤fresh+gs.length)
  exact ⟨gs,ss,out,w,wf,len,check,bound,row_table_append prev
    (BooleanPolynomial.Calculus.fits_reduce (BooleanPolynomial.fits_clause_false n c)) proved ear⟩

def fullGateCost (n R G : Nat) : Nat := G+derivedGateCost n R
def fullProofCost (n R H : Nat) : Nat := H+derivedProofCost n R

theorem simulate_full_step {db f : Formula} {n d fresh R G H : Nat}
    {rows : List Poly} {wires : List RowWires} {s : BooleanPolynomial.Calculus.Step} {r : Poly}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (bd : BooleanPolynomial.Bounded n f) (source : ∀ c∈f,c∈db)
    (bound : ∀ p∈rows,p.length≤R)
    (gb : ∀ c∈f,clauseInputGateCost n c≤G) (hb : ∀ c∈f,clauseInputProofCost n c≤H)
    (ok : BooleanPolynomial.Calculus.next n d f rows s=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧ gs.length≤fullGateCost n R G ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤fullProofCost n R H ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  cases s with
  | input i =>
    cases ref : f[i]? with
    | none => simp [BooleanPolynomial.Calculus.next,BooleanPolynomial.Calculus.raw,ref] at ok
    | some c =>
      obtain ⟨gs,ss,out,w,wf,g,check,h,tab⟩ := simulate_input_step le table bd source ref ok
      have mem := List.mem_of_getElem? ref
      exact ⟨gs,ss,out,w,wf,Nat.le_trans g (Nat.le_trans (gb c mem) (Nat.le_add_right _ _)),
        check,Nat.le_trans h (Nat.le_trans (hb c mem) (Nat.le_add_right _ _)),tab⟩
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

theorem simulate_full_replay {db f : Formula} {n d fresh R G H : Nat}
    {rows result : List Poly} {wires : List RowWires} {src : List BooleanPolynomial.Calculus.Step}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (bd : BooleanPolynomial.Bounded n f) (source : ∀ c∈f,c∈db)
    (gb : ∀ c∈f,clauseInputGateCost n c≤G) (hb : ∀ c∈f,clauseInputProofCost n c≤H)
    (ok : BooleanPolynomial.Calculus.replay n d f src rows=some result)
    (bound : ∀ p∈result,p.length≤R) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out more,
      WellFormed fresh gs ∧ gs.length≤fullGateCost n R G*src.length ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤fullProofCost n R H*src.length ∧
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
      obtain ⟨gs,ps,mid,w,wf,g,check,c,tab⟩ :=
        simulate_full_step le table bd source prior gb hb e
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

theorem empty_row_table (db : Formula) (n fresh : Nat) : RowTable db n fresh [] [] := by
  refine ⟨rfl,?_⟩
  intro i p hp
  simp at hp

/-- Complete proof transport from a successful actual source
refutation, with all gates declared as a single ordered extension
and an actual empty clause in the numbered resolution database.
The input costs still charge intermediate suffix expansions. -/
theorem full_resolution_refutation {f : Formula} {n d R G H : Nat}
    {src : List BooleanPolynomial.Calculus.Step} {result : List Poly}
    (bd : BooleanPolynomial.Bounded n f)
    (gb : ∀ c∈f,clauseInputGateCost n c≤G) (hb : ∀ c∈f,clauseInputProofCost n c≤H)
    (ok : BooleanPolynomial.Calculus.replay n d f src []=some result)
    (bound : ∀ p∈result,p.length≤R) (one : constant n 1∈result) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out,
      WellFormed n gs ∧ gs.length≤fullGateCost n R G*src.length ∧
      run (f++constraints n gs) ss=some out ∧
      ss.length≤fullProofCost n R H*src.length+localSteps 6 3+1 ∧ []∈out := by
  obtain ⟨gs,ps,mid,more,wf,len,check,pl,_,tab⟩ :=
    simulate_full_replay (fresh := n) (Nat.le_refl n) (empty_row_table f n n)
      bd (fun _ h => h) gb hb ok bound
  obtain ⟨qs,out,done,ql,empty⟩ := table_constant_refutation tab one
  refine ⟨gs,ps++qs,out,wf,len,?_,?_,empty⟩
  · rw [run_append,check]
    exact done
  · rw [List.length_append]
    omega

end PvsNP.CNF.ResolutionProof
