import PvsNP.ResolutionCostPolynomial

/-! A single polynomial bound in the actual original CNF word
plus the explicit normalized source row word. The complete
numbered source proof is accepted by its existing checker;
the target is accepted by the existing extended-resolution
word checker (with its native fixed-width mask semantics). -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (Poly constant)
open BooleanPolynomial.Calculus (degreeOK_fits)
open BooleanPolynomial.Calculus.Closure (rowsCode rowCode row_code_length rows_code_length
  replay_chronological replay_length_exact)

theorem flatMap_member_length {α β : Type} (enc : α→List β) {xs : List α}
    {a : α} (h : a∈xs) : (enc a).length≤(xs.flatMap enc).length := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|ht
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

theorem clause_width_encoded {f : Formula} {c : Clause} (h : c∈f) :
    c.length≤(formulaCode f).length := by
  have le := flatMap_member_length clauseCode h
  change (clauseCode c).length≤(formulaCode f).length at le
  rw [clause_length] at le
  omega

theorem explicit_row_term_bound {n : Nat} {rows : List Poly} {p : Poly}
    (fit : BooleanPolynomial.Fits n p) (mem : p∈rows) :
    p.length≤(rowsCode rows).length := by
  have len := flatMap_member_length rowCode mem
  change (rowCode p).length≤(rowsCode rows).length at len
  rw [row_code_length fit] at len
  have le := Nat.mul_le_mul_right p.length (show 1≤n+1 by omega)
  rw [Nat.one_mul] at le
  omega

theorem explicit_width_bound {n : Nat} {rows : List Poly} (one : constant n 1∈rows) :
    n≤(rowsCode rows).length := by
  have len := flatMap_member_length rowCode one
  rw [row_code_length (BooleanPolynomial.fits_constant n 1)] at len
  change (n+1)*1+1≤(rowsCode rows).length at len
  omega

theorem explicit_instruction_bound {n d : Nat} {f : Formula}
    {src : List BooleanPolynomial.Calculus.Step} {rows : List Poly}
    (ok : BooleanPolynomial.Calculus.replay n d f src []=some rows) :
    src.length≤(rowsCode rows).length := by
  have trace := replay_chronological .nil ok
  have fit : ∀ p∈rows,BooleanPolynomial.Fits n p := fun p hp => degreeOK_fits (trace.cap p hp)
  have len := replay_length_exact ok
  rw [rows_code_length fit]
  simp only [List.length_nil,Nat.zero_add] at len
  rw [←len]
  exact Nat.le_add_left _ _

/-- The bound is on explicit row bits, not on a compressed list
of source arithmetic instructions that may expand exponentially.
The accepted extended-resolution word uses actual gate records
and numbered resolution steps, with all references counted. -/
theorem explicit_numbered_reverse_simulation :
    ∃ b : Bound,∀ (f : Formula) (n d : Nat) (src : List BooleanPolynomial.Calculus.Step)
      (rows : List Poly),BooleanPolynomial.Calculus.verify n d f src=true →
      BooleanPolynomial.Calculus.replay n d f src []=some rows →
      ∃ word,ExtendedResolution.verifyWord f word=true ∧
        word.length≤b.atSize ((formulaCode f).length+(rowsCode rows).length) := by
  obtain ⟨b,hb⟩ := full_transport_polynomial
  refine ⟨b,?_⟩
  intro f n d src rows verified checked
  have bd := (BooleanPolynomial.Refutation.bounded_check_iff n f).mp (Bool.and_eq_true_iff.mp verified).1
  have one : constant n 1∈rows := by
    have h := (Bool.and_eq_true_iff.mp verified).2
    rw [checked] at h
    exact List.contains_iff_mem.mp h
  have trace := replay_chronological .nil checked
  let N := (formulaCode f).length
  let R := (rowsCode rows).length
  let x : TransportMeasures := ⟨n,R,N,N,f.length,src.length⟩
  have nle : n≤R := explicit_width_bound one
  have fle := clause_count_encoded f
  have sle : src.length≤R := explicit_instruction_bound checked
  have within : x.Within (N+R) := by
    change n≤N+R ∧ R≤N+R ∧ N≤N+R ∧ N≤N+R ∧ f.length≤N+R ∧ src.length≤N+R
    change f.length≤N at fle
    omega
  have terms : ∀ p∈rows,p.length≤R := fun p hp =>
    explicit_row_term_bound (degreeOK_fits (trace.cap p hp)) hp
  obtain ⟨word,ok,len⟩ := full_resolution_word_uniform bd
    (fun c hc => clause_width_encoded hc) checked terms one
  exact ⟨word,ok,Nat.le_trans len (hb x (N+R) within)⟩

end PvsNP.CNF.ResolutionProof
