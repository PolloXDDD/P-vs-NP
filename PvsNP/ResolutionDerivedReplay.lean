import PvsNP.ResolutionComplementMultiplyStep

/-! Chronological composition of all arithmetic instructions
(addition and both multiplier signs), with uniform explicit row
bounds. Input instructions are deliberately excluded here; their
clause-falsity bridge is still separate. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open PvsNP.CircuitCNF (constraints WellFormed)
open BooleanPolynomial.Calculus (reduce)

theorem raw_var_gate_mono {n a b : Nat} (h : a≤b) : rawVarGateCost n a≤rawVarGateCost n b := by
  have x := Nat.mul_le_mul_left (n+2) h
  have y := Nat.mul_le_mul_left (wordGateBound (n+1)) h
  unfold rawVarGateCost
  omega

theorem raw_var_proof_mono {n a b : Nat} (h : a≤b) : rawVarProofCost n a≤rawVarProofCost n b := by
  have x := dist_zero_cost_mono h
  have y := replace_cost_mono (K := variableFactorCost n) h
  unfold rawVarProofCost
  omega

theorem variable_gate_cost_mono {n a b : Nat} (h : a≤b) : variableGateCost n a≤variableGateCost n b := by
  have x := raw_var_gate_mono (n := n) h
  have y := word_gate_bound_mono h
  have z := Nat.mul_le_mul_left (n+2) h
  unfold variableGateCost reduceRowGateCost
  omega

theorem variable_proof_cost_mono {n a b : Nat} (h : a≤b) : variableProofCost n a≤variableProofCost n b := by
  have x := raw_var_proof_mono (n := n) h
  have y := polynomial_compare_cost_mono (L := n) h h
  unfold variableProofCost reduceRowProofCost
  omega

theorem complement_gate_cost_mono {n a b : Nat} (h : a≤b) : complementGateCost n a≤complementGateCost n b := by
  have x := raw_var_gate_mono (n := n) h
  have z : 2*a≤2*b := by omega
  have y := add_gate_cost_mono (n := n) z z
  unfold complementGateCost
  omega

theorem complement_proof_cost_mono {n a b : Nat} (h : a≤b) : complementProofCost n a≤complementProofCost n b := by
  have x := raw_var_proof_mono (n := n) h
  have z : 2*a≤2*b := by omega
  have y := add_proof_cost_mono (n := n) z z
  unfold complementProofCost
  omega

theorem multiply_gate_cost_mono {n a b : Nat} (h : a≤b) : multiplyGateCost n a≤multiplyGateCost n b :=
  Nat.add_le_add (variable_gate_cost_mono h) (complement_gate_cost_mono h)

theorem multiply_proof_cost_mono {n a b : Nat} (h : a≤b) : multiplyProofCost n a≤multiplyProofCost n b :=
  Nat.add_le_add (variable_proof_cost_mono h) (complement_proof_cost_mono h)

def derivedGateCost (n r : Nat) : Nat := addGateCost n (2*r) (2*r)+multiplyGateCost n r
def derivedProofCost (n r : Nat) : Nat := addProofCost n (2*r) (2*r)+multiplyProofCost n r

def DerivedOnly : BooleanPolynomial.Calculus.Step→Prop
  | .input _ => False
  | .add _ _ => True
  | .multiply _ _ => True

/-- One actual accepted arithmetic instruction is simulated without
the caller supplying its operands: the source lookup determines
them. An explicit upper bound on every prior row controls size. -/
theorem simulate_derived_step {db f : Formula} {n d fresh R : Nat}
    {rows : List Poly} {wires : List RowWires} {s : BooleanPolynomial.Calculus.Step} {r : Poly}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (bound : ∀ p∈rows,p.length≤R) (kind : DerivedOnly s)
    (ok : BooleanPolynomial.Calculus.next n d f rows s=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧ gs.length≤derivedGateCost n R ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤derivedProofCost n R ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  cases s with
  | input i => exact False.elim kind
  | add i j =>
    cases l : rows[i]? with
    | none => simp [BooleanPolynomial.Calculus.next,BooleanPolynomial.Calculus.raw,l] at ok
    | some p =>
      cases h : rows[j]? with
      | none => simp [BooleanPolynomial.Calculus.next,BooleanPolynomial.Calculus.raw,l,h] at ok
      | some q =>
        obtain ⟨gs,ss,out,w,wf,g,check,c,tab⟩ := simulate_add_step_uniform le table l h ok
        have a := bound p (List.mem_of_getElem? l)
        have b := bound q (List.mem_of_getElem? h)
        have sum : p.length+q.length≤2*R := by omega
        exact ⟨gs,ss,out,w,wf,Nat.le_trans (Nat.le_trans g (add_gate_cost_mono sum sum))
          (Nat.le_add_right _ _),check,Nat.le_trans (Nat.le_trans c (add_proof_cost_mono sum sum))
          (Nat.le_add_right _ _),tab⟩
  | multiply j l =>
    cases ref : rows[j]? with
    | none => simp [BooleanPolynomial.Calculus.next,BooleanPolynomial.Calculus.raw,ref] at ok
    | some p =>
      obtain ⟨gs,ss,out,w,wf,g,check,c,tab⟩ := simulate_multiply_step le table ref ok
      have b := bound p (List.mem_of_getElem? ref)
      exact ⟨gs,ss,out,w,wf,Nat.le_trans (Nat.le_trans g (multiply_gate_cost_mono b))
        (Nat.le_add_left _ _),check,Nat.le_trans (Nat.le_trans c (multiply_proof_cost_mono b))
        (Nat.le_add_left _ _),tab⟩

theorem polynomial_replay_keep {n d : Nat} {f : Formula}
    {ss : List BooleanPolynomial.Calculus.Step} {rows out : List Poly}
    (ok : BooleanPolynomial.Calculus.replay n d f ss rows=some out) :
    ∀ p∈rows,p∈out := by
  induction ss generalizing rows with
  | nil =>
    have e : rows=out := Option.some.inj ok
    subst out
    exact fun _ h => h
  | cons s ss ih =>
    simp only [BooleanPolynomial.Calculus.replay] at ok
    cases e : BooleanPolynomial.Calculus.next n d f rows s with
    | none => simp [e] at ok
    | some r =>
      rw [e] at ok
      change BooleanPolynomial.Calculus.replay n d f ss (rows++[r])=some out at ok
      exact fun p hp => ih ok p (List.mem_append_left _ hp)

/-- A whole accepted arithmetic segment can be converted into a
single extended resolution run. All fresh gates are declared first;
the source row bound is in the actual expanded final table. This
statement does not yet accept any input instructions. -/
theorem simulate_derived_replay {db f : Formula} {n d fresh R : Nat}
    {rows result : List Poly} {wires : List RowWires} {src : List BooleanPolynomial.Calculus.Step}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (only : ∀ s∈src,DerivedOnly s)
    (ok : BooleanPolynomial.Calculus.replay n d f src rows=some result)
    (bound : ∀ p∈result,p.length≤R) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out more,
      WellFormed fresh gs ∧ gs.length≤derivedGateCost n R*src.length ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤derivedProofCost n R*src.length ∧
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
        simulate_derived_step le table prior (only s (by simp)) e
      obtain ⟨hs,qs,out,more,hw,h,rest,k,ml,fin⟩ := ih (by omega) tab
        (fun t ht => only t (by simp [ht])) ok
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

end PvsNP.CNF.ResolutionProof
