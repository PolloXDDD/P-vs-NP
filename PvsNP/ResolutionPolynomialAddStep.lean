import PvsNP.ResolutionPolynomialAdd

/-! Connect the local addition construction to the real numbered
polynomial-calculus step and chronological row lookup. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly)
open PvsNP.CircuitCNF (constraints WellFormed)
open BooleanPolynomial.Calculus (reduce)

def RowTable (db : Formula) (n fresh : Nat) (rows : List Poly) (wires : List RowWires) : Prop :=
  rows.length=wires.length ∧
    ∀ (i : Nat) (p : Poly),rows[i]?=some p→∃ w : RowWires,wires[i]?=some w ∧ BooleanPolynomial.Fits n p ∧
      w.Proved db n p ∧ w.Earlier fresh

theorem row_table_extend {db out : Formula} {n start fresh : Nat}
    {rows : List Poly} {wires : List RowWires}
    (h : RowTable db n start rows wires) (inc : ∀ c∈db,c∈out) (le : start≤fresh) :
    RowTable out n fresh rows wires := by
  refine ⟨h.1,?_⟩
  intro i p hp
  obtain ⟨w,hw,fit,proved,earlier⟩ := h.2 i p hp
  exact ⟨w,hw,fit,proved.extend inc,earlier.mono le⟩

theorem row_table_append {db : Formula} {n fresh : Nat} {rows : List Poly} {wires : List RowWires}
    {p : Poly} {w : RowWires}
    (h : RowTable db n fresh rows wires) (fit : BooleanPolynomial.Fits n p)
    (proved : w.Proved db n p) (earlier : w.Earlier fresh) :
    RowTable db n fresh (rows++[p]) (wires++[w]) := by
  refine ⟨by simp [h.1],?_⟩
  intro i r hr
  by_cases e : i<rows.length
  · rw [List.getElem?_append_left e] at hr
    obtain ⟨z,hz,zf,zp,ze⟩ := h.2 i r hr
    have ew : i<wires.length := by simpa [← h.1] using e
    exact ⟨z,by rwa [List.getElem?_append_left ew],zf,zp,ze⟩
  · have bound := (List.getElem?_eq_some_iff.mp hr).1
    have eq : i=rows.length := by simp only [List.length_append,List.length_cons,List.length_nil] at bound; omega
    subst i
    have er : r=p := by simpa using hr.symm
    subst r
    exact ⟨w,by simp [h.1],fit,proved,earlier⟩

theorem next_add_exact {n d : Nat} {f : Formula} {rows : List Poly} {i j : Nat} {p q r : Poly}
    (l : rows[i]?=some p) (h : rows[j]?=some q)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.add i j)=some r) :
    r=reduce (p++q) := by
  unfold BooleanPolynomial.Calculus.next BooleanPolynomial.Calculus.raw at ok
  simp only [l,h] at ok
  change (if BooleanPolynomial.Calculus.degreeOK n d (reduce (p++q)) then some (reduce (p++q)) else none)=some r at ok
  split at ok
  · exact (Option.some.inj ok).symm
  · contradiction

/-- The two references are looked up in the actual previously
computed polynomial rows and in the matching table of proved circuit
rows. Only a successful real next step is simulated. The output
table retains every old row unchanged, with the new row appended. -/
theorem simulate_add_step {db f : Formula} {n d fresh i j : Nat}
    {rows : List Poly} {wires : List RowWires} {p q r : Poly}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (l : rows[i]?=some p) (h : rows[j]?=some q)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.add i j)=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧
      gs.length≤addGateCost n (p.length+q.length) r.length ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤addProofCost n (p.length+q.length) r.length ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  have er := next_add_exact l h ok
  subst r
  obtain ⟨a,ha,af,ap,ea⟩ := table.2 i p l
  obtain ⟨b,hb,bf,bp,eb⟩ := table.2 j q h
  obtain ⟨extra,wf,len,earlier,ss,out,check,bound,proved⟩ :=
    allocated_polynomial_add le af bf ap bp ea eb
  let gs := addBase fresh a b p q++extra
  let w := addResult fresh a b p q
  have inc : ∀ c∈db,c∈out := fun c hc => run_subset check c (List.mem_append_left _ hc)
  have prev := row_table_extend table inc (by omega : fresh≤fresh+gs.length)
  exact ⟨gs,ss,out,w,wf,len,check,bound,row_table_append prev (BooleanPolynomial.Calculus.fits_reduce
    (fits_append af bf)) proved earlier⟩

/-- Uniform bounds using just the explicit operand term counts,
since the actual reduced addition row never has more terms than
their raw concatenation. -/
theorem simulate_add_step_uniform {db f : Formula} {n d fresh i j : Nat}
    {rows : List Poly} {wires : List RowWires} {p q r : Poly}
    (le : n≤fresh) (table : RowTable db n fresh rows wires)
    (l : rows[i]?=some p) (h : rows[j]?=some q)
    (ok : BooleanPolynomial.Calculus.next n d f rows (.add i j)=some r) :
    ∃ gs : List PvsNP.CircuitCNF.Gate, ∃ ss out w,
      WellFormed fresh gs ∧
      gs.length≤addGateCost n (p.length+q.length) (p.length+q.length) ∧
      run (db++constraints fresh gs) ss=some out ∧
      ss.length≤addProofCost n (p.length+q.length) (p.length+q.length) ∧
      RowTable out n (fresh+gs.length) (rows++[r]) (wires++[w]) := by
  obtain ⟨gs,ss,out,w,wf,g,check,s,tab⟩ := simulate_add_step le table l h ok
  have rl : r.length≤p.length+q.length := by
    rw [next_add_exact l h ok,← List.length_append]
    exact BooleanPolynomial.Calculus.Closure.reduction_length_le _
  exact ⟨gs,ss,out,w,wf,Nat.le_trans g (add_gate_cost_mono (Nat.le_refl _) rl),
    check,Nat.le_trans s (add_proof_cost_mono (Nat.le_refl _) rl),tab⟩

end PvsNP.CNF.ResolutionProof
