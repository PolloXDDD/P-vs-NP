import PvsNP.BooleanPCEncodedSize

/-! An explicit binary representation of normal polynomial rows.
Each monomial has one start bit and its full support mask; each
row ends with a zero bit. The coefficient is one by normalization.
We count row data only, not any additional proof references. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

def rowCode (p : Poly) : Bits :=
  p.flatMap (fun t => true::t.1) ++ [false]

def rowsCode (rows : List Poly) : Bits := rows.flatMap rowCode

theorem row_code_length {n : Nat} {p : Poly} (fit : Fits n p) :
    (rowCode p).length=(n+1)*p.length+1 := by
  induction p with
  | nil => simp [rowCode]
  | cons t ts ih =>
    have tail := ih (fun u hu => fit u (by simp [hu]))
    have len := fit t (by simp)
    unfold rowCode at tail ⊢
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ⊢
    rw [len]
    simp only [List.length_append,List.length_cons,List.length_nil] at tail
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem rows_code_length {n : Nat} {rows : List Poly} (fit : ∀ p∈rows,Fits n p) :
    (rowsCode rows).length=(n+1)*sparseSize rows+rows.length := by
  induction rows with
  | nil => simp [rowsCode,sparseSize]
  | cons p ps ih =>
    have tail := ih (fun q hq => fit q (by simp [hq]))
    simp only [rowsCode,List.flatMap_cons,List.length_append,sparseSize,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    rw [row_code_length (fit p (by simp)),tail,Nat.mul_add]
    omega

theorem sparse_le_rows_code {n d : Nat} {inputs rows : List Poly}
    (trace : Chronological n d inputs rows) : sparseSize rows≤(rowsCode rows).length := by
  rw [rows_code_length (fun p hp => degreeOK_fits (trace.cap p hp))]
  have h := Nat.mul_le_mul_right (sparseSize rows) (show 1≤n+1 by omega)
  simp at h
  omega

def ExplicitPolynomialBounded : Prop :=
  ∃ b : Bound, ∀ f : Formula, ¬Satisfiable f →
    ∃ m d rows, BooleanPolynomial.Bounded m f ∧
      RefutingTrace m d (polynomialInputs m f) rows ∧
      (rowsCode rows).length≤b.atSize (formulaCode f).length

/-- No polynomial bound on the explicit row bits is possible, even
when the proof may choose arbitrary ambient dimension and degree. -/
theorem not_explicit_polynomial_bounded : ¬ExplicitPolynomialBounded := by
  rintro ⟨b,small⟩
  obtain ⟨_,f,_,_,_,unsat,_,_,barrier⟩ := explicit_sparse_no_polynomial b.c b.k
  obtain ⟨m,d,rows,bm,trace,size⟩ := small f unsat
  have lt := barrier m d rows bm trace
  have le := sparse_le_rows_code trace.1
  unfold Bound.atSize at size
  omega

theorem explicit_trace_complete {f : Formula} (unsat : ¬Satisfiable f) :
    ∃ n d rows, BooleanPolynomial.Bounded n f ∧
      RefutingTrace n d (polynomialInputs n f) rows := by
  let n := (formulaCode f).length
  have bd : BooleanPolynomial.Bounded n f := fun c hc l hl => lit_lt_formula hc hl
  have h := (exported_full_iff bd).mpr unsat
  obtain ⟨ss,exported⟩ := h
  obtain ⟨rows,_,trace⟩ := checked_refuting_trace (export_verified exported)
  exact ⟨n,n,rows,bd,trace⟩

/-- The same impossibility holds for the numbered checker if its
complete replay rows must be included in the certificate. -/
theorem numbered_no_polynomial_explicit_bits (b : Bound) :
    ∃ f, ¬Satisfiable f ∧ ¬LanguageOfCNF (formulaCode f) ∧
      (∀ m d ss rows,Calculus.verify m d f ss=true → replay m d f ss []=some rows →
        b.atSize (formulaCode f).length<(rowsCode rows).length) := by
  obtain ⟨f,unsat,notLang,barrier⟩ := numbered_sparse_no_polynomial b.c b.k
  refine ⟨f,unsat,notLang,?_⟩
  intro m d ss rows ok run
  have tr := replay_chronological .nil run
  exact Nat.lt_of_lt_of_le (barrier m d ss rows ok run) (sparse_le_rows_code tr)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
