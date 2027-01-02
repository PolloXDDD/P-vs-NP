import PvsNP.BooleanPCChronologicalMultiply
import PvsNP.BooleanPCAdditiveER
import PvsNP.BooleanPCEncodedSize

/-! Chronological transport of actual resolution steps after ordered
extension elimination. The budget charges expanded semantic rows,
including both pivot-stripped parent factors. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints)
open VariableElimination (strip resolve)
open ResolutionProof (valid)

def semanticRow (n m start : Nat) (gs : List Gate) (c : Clause) : Poly :=
  circuitSub n m start gs (reduce (clauseFalse m c))

theorem source_row_cap (m : Nat) (c : Clause) :
    degreeOK m (m+1) (reduce (clauseFalse m c))=true :=
  cap_mono (reduce_full_cap (fits_clause_false m c)) (by omega)

theorem semantic_row_fit (n m start : Nat) (gs : List Gate) (c : Clause) :
    Fits n (semanticRow n m start gs c) :=
  degreeOK_fits (circuit_sub_cap (source_row_cap m c))

theorem semantic_row_normal (n m start : Nat) (gs : List Gate) (c : Clause) :
    NormalRow (semanticRow n m start gs c) := normal_reduce _

theorem semantic_row_eval {n m start : Nat} {gs : List Gate} {c : Clause}
    {a : Bits} (al : a.length=n) (wf : WellFormed start gs)
    (sm : start+gs.length≤m) :
    odd (eval a (semanticRow n m start gs c))=
      odd (eval (liftedRun n m start gs a) (reduce (clauseFalse m c))) :=
  circuit_sub_eval (source_row_cap m c) al wf sm

theorem semantic_resolve_equiv {n m start x : Nat} {gs : List Gate} {p q : Clause}
    (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (pb : ∀ l∈p,l.index<m) (qb : ∀ l∈q,l.index<m) (v : valid x p q=true) :
    let S := semanticRow n m start gs
    Equivalent n (reduce (reduce (mul (S p) (S (strip x q)))++
      reduce (mul (S q) (S (strip x p))))) (S (resolve x p q)) := by
  dsimp only
  intro a al
  have f (c : Clause) : Fits a.length (semanticRow n m start gs c) :=
    al ▸ semantic_row_fit n m start gs c
  rw [odd_reduce,eval_append,odd_add,odd_reduce,odd_reduce,
    eval_mul (f p) (f (strip x q)),eval_mul (f q) (f (strip x p)),
    odd_mul,odd_mul,semantic_row_eval al wf sm,semantic_row_eval al wf sm,
    semantic_row_eval al wf sm,semantic_row_eval al wf sm,semantic_row_eval al wf sm]
  let b := liftedRun n m start gs a
  have bl : b.length=m := lifted_run_length _ _ _ _ _
  have h := resolved_row_equiv pb qb v b bl
  have fit (c : Clause) : Fits b.length (reduce (clauseFalse m c)) :=
    by rw [bl]; exact fits_reduce (fits_clause_false m c)
  rw [odd_reduce,eval_append,odd_add,eval_mul (fit p) (fit (strip x q)),
    eval_mul (fit q) (fit (strip x p)),odd_mul,odd_mul] at h
  exact h

def semanticProductBudget (n R : Nat) : Nat := R*((n+1)*R+R*R)
def semanticStepBudget (n R : Nat) : Nat := 2*semanticProductBudget n R+R

theorem Chronological.append_bounded_product {n R : Nat} {inputs rows : List Poly}
    {p q : Poly} (h : Chronological n n inputs rows) (hp : p∈rows)
    (qf : Fits n q) (norm : NormalRow q) (pl : p.length≤R) (ql : q.length≤R) :
    ∃ tail,Chronological n n inputs (rows++tail) ∧
      reduce (mul p q)∈rows++tail ∧ sparseSize tail≤semanticProductBudget n R := by
  obtain ⟨tail,hr,mem,_,size⟩ := h.append_polynomial_bounded hp qf norm.2 ql
  refine ⟨tail,hr,mem,Nat.le_trans size ?_⟩
  apply Nat.mul_le_mul ql
  exact Nat.add_le_add (Nat.mul_le_mul_left _ pl) (Nat.mul_le_mul_right _ pl)

/-- One actual resolution step, reusing parent rows already stored.
The stripped factors are multipliers, not new axioms. -/
theorem semantic_append_step {n m start x R : Nat} {gs : List Gate}
    {inputs rows : List Poly} {p q : Clause}
    (h : Chronological n n inputs rows)
    (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (pb : ∀ l∈p,l.index<m) (qb : ∀ l∈q,l.index<m) (v : valid x p q=true)
    (hp : semanticRow n m start gs p∈rows) (hq : semanticRow n m start gs q∈rows)
    (pl : (semanticRow n m start gs p).length≤R)
    (ql : (semanticRow n m start gs q).length≤R)
    (ps : (semanticRow n m start gs (strip x p)).length≤R)
    (qs : (semanticRow n m start gs (strip x q)).length≤R)
    (rl : (semanticRow n m start gs (resolve x p q)).length≤R) :
    ∃ tail,Chronological n n inputs (rows++tail) ∧
      semanticRow n m start gs (resolve x p q)∈rows++tail ∧
      sparseSize tail≤semanticStepBudget n R := by
  obtain ⟨a,ha,ma,sa⟩ := h.append_bounded_product hp
    (semantic_row_fit n m start gs (strip x q))
    (semantic_row_normal n m start gs (strip x q)) pl qs
  obtain ⟨b,hb,mb,sb⟩ := ha.append_bounded_product (List.mem_append_left _ hq)
    (semantic_row_fit n m start gs (strip x p))
    (semantic_row_normal n m start gs (strip x p)) ql ps
  let z := semanticRow n m start gs (resolve x p q)
  have hz := Chronological.snoc hb
    (RowRule.add (List.mem_append_left _ ma) mb (semantic_resolve_equiv wf sm pb qb v))
    (full_cap_of_fits (semantic_row_fit n m start gs (resolve x p q)))
    (semantic_row_normal n m start gs (resolve x p q))
  refine ⟨a++b++[z],by simpa [List.append_assoc] using hz,by simp [z],?_⟩
  rw [sparse_append,sparse_append,sparse_singleton,semanticStepBudget]
  change z.length≤R at rl
  omega


/-- A semantic density bound for the actual database and every
single-variable strip of its clauses. This is stronger than bounding
only those strips used by the numbered resolution steps. -/
def SemanticDensity (S : Clause→Poly) (out : Formula) (R : Nat) : Prop :=
  ∀ c∈out,(S c).length≤R ∧ ∀ x,(S (strip x c)).length≤R

theorem semantic_run_trace {n m start R : Nat} {gs : List Gate}
    {inputs rows : List Poly} {f out : Formula} {ss : List ResolutionProof.Step}
    (h : Chronological n n inputs rows)
    (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (bd : BooleanPolynomial.Bounded m f)
    (present : ∀ c∈f,semanticRow n m start gs c∈rows)
    (density : SemanticDensity (semanticRow n m start gs) out R)
    (ok : ResolutionProof.run f ss=some out) :
    ∃ tail,Chronological n n inputs (rows++tail) ∧
      (∀ c∈out,semanticRow n m start gs c∈rows++tail) ∧
      sparseSize tail≤ss.length*semanticStepBudget n R := by
  induction ss generalizing f rows with
  | nil =>
    simp [ResolutionProof.run] at ok
    subst out
    exact ⟨[],by simpa using h,by simpa using present,by simp [sparseSize]⟩
  | cons s ss ih =>
    cases e : ResolutionProof.step f s with
    | none => simp [ResolutionProof.run,e] at ok
    | some g =>
      have rest : ResolutionProof.run g ss=some out := by
        simpa [ResolutionProof.run,e] using ok
      obtain ⟨p,q,hp,hq,v,defg⟩ := ResolutionProof.step_spec e
      have pm := List.mem_of_getElem? hp
      have qm := List.mem_of_getElem? hq
      have dp := density p (ResolutionProof.run_subset rest p (ResolutionProof.step_subset e p pm))
      have dq := density q (ResolutionProof.run_subset rest q (ResolutionProof.step_subset e q qm))
      have dr := density (resolve s.pivot p q) (ResolutionProof.run_subset rest _ (by rw [defg]; simp))
      obtain ⟨a,ha,ma,sa⟩ := semantic_append_step h wf sm (bd p pm) (bd q qm) v
        (present p pm) (present q qm) dp.1 dq.1 (dp.2 _) (dq.2 _) dr.1
      have next : ∀ c∈g,semanticRow n m start gs c∈rows++a := by
        intro c hc
        rw [defg] at hc
        rcases List.mem_append.mp hc with old|new
        · exact List.mem_append_left _ (present c old)
        · simp at new
          subst c
          exact ma
      obtain ⟨b,hb,mb,sb⟩ := ih ha (ResolutionProof.Mask.step_bounded e bd) next rest
      refine ⟨a++b,by simpa [List.append_assoc] using hb,
        fun c hc => by simpa [List.append_assoc] using mb c hc,?_⟩
      rw [sparse_append,List.length_cons,Nat.succ_mul]
      omega

theorem semantic_initial_trace {n m start R : Nat} {gs : List Gate}
    {f g : Formula} (ns : n≤start) (wf : WellFormed start gs)
    (sm : start+gs.length≤m) (bd : BooleanPolynomial.Bounded n f)
    (sub : ∀ c∈g,c∈f++constraints start gs)
    (density : ∀ c∈g,(semanticRow n m start gs c).length≤R) :
    ∃ rows,Chronological n n (polynomialInputs n f) rows ∧
      (∀ c∈g,semanticRow n m start gs c∈rows) ∧ sparseSize rows≤g.length*R := by
  induction g with
  | nil => exact ⟨[],.nil,by simp,by simp [sparseSize]⟩
  | cons c cs ih =>
    obtain ⟨rows,h,mem,size⟩ := ih (fun c hc => sub c (by simp [hc]))
      (fun c hc => density c (by simp [hc]))
    let z := semanticRow n m start gs c
    have rule : RowRule n (polynomialInputs n f) rows z := by
      rcases List.mem_append.mp (sub c (by simp)) with orig|gate
      · exact .input (List.mem_map.mpr ⟨c,orig,rfl⟩)
          (circuit_sub_original_row ns wf sm (bd c orig) (source_row_cap m c))
      · exact .zero (circuit_sub_gate_row wf sm gate (source_row_cap m c))
    have hz := Chronological.snoc h rule (full_cap_of_fits (semantic_row_fit n m start gs c))
      (semantic_row_normal n m start gs c)
    refine ⟨rows++[z],hz,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|old
      · simp [z]
      · exact List.mem_append_left _ (mem k old)
    · rw [sparse_append,sparse_singleton,List.length_cons,Nat.succ_mul]
      have zl : z.length≤R := density c (by simp)
      omega

theorem semantic_empty_one {n m start : Nat} {gs : List Gate}
    (wf : WellFormed start gs) (sm : start+gs.length≤m) :
    Equivalent n (semanticRow n m start gs []) (constant n 1) := by
  intro a al
  rw [semantic_row_eval al wf sm,odd_reduce]
  exact (const_eval_odd (lifted_run_length _ _ _ _ _)).trans (const_eval_odd al).symm

theorem normal_constant_one (n : Nat) : NormalRow (constant n 1) := by
  simp [NormalRow,Unique,constant]

/-- A complete transported trace, with no unfolded proof trees and no
extension variables in the destination. The extra final row is one. -/
theorem semantic_resolution_refutation {n m start R : Nat} {gs : List Gate}
    {f out : Formula} {ss : List ResolutionProof.Step}
    (ns : n≤start) (wf : WellFormed start gs) (sm : start+gs.length≤m)
    (bd : BooleanPolynomial.Bounded n f)
    (ab : BooleanPolynomial.Bounded m (f++constraints start gs))
    (density : SemanticDensity (semanticRow n m start gs) out R)
    (ok : ResolutionProof.run (f++constraints start gs) ss=some out)
    (empty : []∈out) :
    ∃ rows,RefutingTrace n n (polynomialInputs n f) rows ∧
      sparseSize rows≤(f++constraints start gs).length*R+
        ss.length*semanticStepBudget n R+1 := by
  obtain ⟨rows,h,present,size⟩ := semantic_initial_trace ns wf sm bd
    (g := f++constraints start gs) (fun _ hc => hc)
    (fun c hc => (density c (ResolutionProof.run_subset ok c hc)).1)
  obtain ⟨tail,ht,mem,st⟩ := semantic_run_trace h wf sm ab present density ok
  have hz := Chronological.snoc ht (RowRule.copy (mem [] empty) (semantic_empty_one wf sm))
    (degree_constant n n) (normal_constant_one n)
  refine ⟨rows++tail++[constant n 1],⟨hz,by simp⟩,?_⟩
  rw [sparse_append,sparse_append,sparse_singleton]
  change sparseSize rows+sparseSize tail+1≤_
  omega


def ERSemanticDensity (n : Nat) (f : Formula) (p : ExtendedResolution.Certificate)
    (R : Nat) : Prop :=
  let start := (formulaCode f).length
  let m := start+p.records.length
  ∃ out,ResolutionProof.run (p.extended start f) p.steps=some out ∧
    SemanticDensity (semanticRow n m start p.gates) out R

theorem er_semantic_trace {n R : Nat} {f : Formula} {p : ExtendedResolution.Certificate}
    (bd : BooleanPolynomial.Bounded n f) (ns : n≤(formulaCode f).length)
    (checked : ExtendedResolution.verify f p=true) (density : ERSemanticDensity n f p R) :
    ∃ rows,RefutingTrace n n (polynomialInputs n f) rows ∧
      sparseSize rows≤(f.length+4*p.records.length)*R+
        p.steps.length*semanticStepBudget n R+1 := by
  obtain ⟨valid,verify⟩ := ExtendedResolution.verify_exact.mp checked
  obtain ⟨out,ok,empty⟩ := (ResolutionProof.verify_iff _ _).mp verify
  obtain ⟨g,run,den⟩ := density
  have same : g=out := Option.some.inj (run.symm.trans ok)
  subst g
  let start := (formulaCode f).length
  let m := start+p.records.length
  have wf : WellFormed start p.gates := ExtendedResolution.records_well_formed valid
  have plen : p.gates.length=p.records.length := by simp [ExtendedResolution.Certificate.gates]
  have sm : start+p.gates.length≤m := by rw [plen]; exact Nat.le_refl _
  have ab := extension_cnf_bounded (fun c hc l hl => Nat.lt_of_lt_of_le (bd c hc l hl) ns) wf sm
  obtain ⟨rows,trace,size⟩ := semantic_resolution_refutation ns wf sm bd ab den ok empty
  refine ⟨rows,trace,Nat.le_trans size ?_⟩
  have gateLen := PvsNP.CircuitCNF.constraints_clauses start p.gates
  rw [plen] at gateLen
  have le := Nat.mul_le_mul_right R (Nat.add_le_add_left gateLen f.length)
  change (f.length+(constraints (formulaCode f).length p.gates).length)*R≤_ at le
  rw [List.length_append]
  omega

/-- The earlier sparse obstruction is inherited by extended resolution
if semantic density is charged. It does not lower-bound unrestricted
ER length alone: a compact extension can expand exponentially. -/
theorem width_three_er_sparse_tradeoff {q : Nat} (qp : 0<q) :
    let n := sparseFamilyDimension q
    ∃ f,BooleanPolynomial.Bounded n f ∧ (∀ c∈f,c.length=3) ∧ f.length=6*n ∧
      ¬Satisfiable f ∧ ∀ p : ExtendedResolution.Certificate,
        ExtendedResolution.verify f p=true → ∀ R,ERSemanticDensity n f p R →
        2^q≤(f.length+4*p.records.length)*R+p.steps.length*semanticStepBudget n R+1 := by
  obtain ⟨f,bd,width,len,unsat,_,hard⟩ := width_three_all_dimensions qp
  have count := ResolutionProof.clause_count_encoded f
  have ns : sparseFamilyDimension q≤(formulaCode f).length := by omega
  refine ⟨f,bd,width,len,unsat,?_⟩
  intro p checked R den
  obtain ⟨rows,trace,size⟩ := er_semantic_trace bd ns checked den
  exact Nat.le_trans (hard _ _ _ bd trace) size

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
