import PvsNP.AffineFourier

/-! Exact dyadic scaling. Each row indicator is represented by
(1 + phase(rhs)*chi(mask))/2. A clause subtracts the product of its
false-row indicators from one. The zero-mode yields the count. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Term Poly normalize coefficient constant sub)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and total total_mul)

def rowNumerator (n : Nat) (r : Row) : Poly :=
  normalize [(List.replicate n false,1),(pad n r.1,phase r.2)]

theorem row_numerator_eval (n : Nat) (r : Row) (a : Bits) :
    eval a (rowNumerator n r)=2*indicator (rowTest r a) := by
  rw [rowNumerator,eval_normalize]
  simp only [eval,Int.one_mul,Int.add_zero,chi,pad,dot_append_zeros,zero_replicate_dot,rowTest]
  cases r.2 <;> cases dot r.1 a <;> decide

theorem row_numerator_fits {n : Nat} {r : Row} (hr : r.1.length≤n) :
    BooleanPolynomial.Fits n (rowNumerator n r) := by
  apply BooleanPolynomial.fits_normalize
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · simp
  · exact pad_length hr

def rowProduct (n : Nat) : System → Poly
  | [] => constant n 1
  | r::rs => mul (rowNumerator n r) (rowProduct n rs)

theorem row_product_eval (n : Nat) (rs : System) (a : Bits) :
    eval a (rowProduct n rs)=(2:Int)^rs.length*indicator (systemTest rs a) := by
  induction rs with
  | nil => simp [rowProduct,eval_constant,systemTest,indicator]
  | cons r rs ih =>
    rw [rowProduct,eval_mul,row_numerator_eval,ih,Union.Triple.cons_test,indicator_and,
      List.length_cons,Int.pow_succ]
    ac_rfl

theorem row_product_fits {n : Nat} {rs : System} (hr : Bounded n rs) :
    BooleanPolynomial.Fits n (rowProduct n rs) := by
  induction rs with
  | nil => exact BooleanPolynomial.fits_constant _ _
  | cons r rs ih =>
    exact fits_mul (row_numerator_fits (hr r (by simp))) (ih (fun t ht => hr t (by simp [ht])))

def clauseNumerator (n : Nat) (c : List FormLiteral) : Poly :=
  normalize (sub (constant n ((2:Int)^c.length)) (rowProduct n (falseRows c)))

theorem clause_numerator_eval (n : Nat) (c : List FormLiteral) (a : Bits) :
    eval a (clauseNumerator n c)=(2:Int)^c.length*indicator (formClauseTest c a) := by
  rw [clauseNumerator,eval_normalize,eval_sub,eval_constant,row_product_eval,false_rows_exact]
  have e : (falseRows c).length=c.length := by simp [falseRows]
  rw [e]
  cases formClauseTest c a <;> simp [indicator]

theorem clause_numerator_fits {n : Nat} {c : List FormLiteral}
    (h : ∀ l∈c,l.1.1.length≤n) : BooleanPolynomial.Fits n (clauseNumerator n c) :=
  BooleanPolynomial.fits_normalize (BooleanPolynomial.fits_sub
    (BooleanPolynomial.fits_constant _ _) (row_product_fits (false_rows_bounded h)))

def degree (f : FormCNF) : Nat := (f.map List.length).sum

def formulaProduct (n : Nat) : FormCNF → Poly
  | [] => constant n 1
  | c::f => mul (clauseNumerator n c) (formulaProduct n f)

theorem formula_product_eval (n : Nat) (f : FormCNF) (a : Bits) :
    eval a (formulaProduct n f)=(2:Int)^degree f*indicator (testForms f a) := by
  induction f with
  | nil => simp [formulaProduct,eval_constant,degree,testForms,indicator]
  | cons c f ih =>
    rw [formulaProduct,eval_mul,clause_numerator_eval,ih]
    change _=(2:Int)^(c.length+degree f)*indicator (formClauseTest c a && testForms f a)
    rw [Int.pow_add,indicator_and]
    ac_rfl

theorem formula_product_fits {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    BooleanPolynomial.Fits n (formulaProduct n f) := by
  induction f with
  | nil => exact BooleanPolynomial.fits_constant _ _
  | cons c f ih =>
    exact fits_mul (clause_numerator_fits (fun l hl => hf c (by simp) l hl))
      (ih (fun d hd l hl => hf d (by simp [hd]) l hl))

def numerator (n : Nat) (rs : System) (f : FormCNF) : Poly :=
  mul (rowProduct n rs) (formulaProduct n f)

theorem numerator_eval (n : Nat) (rs : System) (f : FormCNF) (a : Bits) :
    eval a (numerator n rs f)=(2:Int)^(rs.length+degree f)*
      indicator (systemTest rs a && testForms f a) := by
  rw [numerator,eval_mul,row_product_eval,formula_product_eval,Int.pow_add,indicator_and]
  ac_rfl

theorem numerator_fits {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) : BooleanPolynomial.Fits n (numerator n rs f) :=
  fits_mul (row_product_fits hr) (formula_product_fits hf)

def zeroMode (n : Nat) (rs : System) (f : FormCNF) : Int :=
  coefficient (List.replicate n false) (numerator n rs f)

/-- Two integer products are exactly equal, without floating point
or a unit-cost assumption for large coefficients. -/
theorem zero_mode_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    (2:Int)^n*zeroMode n rs f=(2:Int)^(rs.length+degree f)*Int.ofNat (countForms n rs f) := by
  rw [zeroMode,←total_eval (numerator_fits hr hf)]
  have e : total n (fun a => eval a (numerator n rs f))=
      total n (fun a => (2:Int)^(rs.length+degree f)*indicator (systemTest rs a && testForms f a)) :=
    DecisionDiagram.Branching.CoverTable.Signed.total_congr n (fun a _ => numerator_eval n rs f a)
  rw [e,total_mul,total_filter_length,count_forms_exact hr hf]
  rfl

def decide (n : Nat) (rs : System) (f : FormCNF) : Bool := zeroMode n rs f>0

theorem decide_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    decide n rs f=true ↔ countForms n rs f>0 := by
  have h := zero_mode_exact hr hf
  have p : (0:Int)<2^n := Int.pow_pos (show (0:Int)<2 by decide)
  have q : (0:Int)<2^(rs.length+degree f) := Int.pow_pos (show (0:Int)<2 by decide)
  change (Decidable.decide (0<zeroMode n rs f)=true) ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro pos
    have t := Int.mul_pos p pos
    rw [h] at t
    have z := Int.pos_of_mul_pos_right t q
    exact Int.natCast_pos.mp z
  · intro pos
    have t := Int.mul_pos q (show 0<Int.ofNat (countForms n rs f) from Int.natCast_pos.mpr pos)
    rw [←h] at t
    exact Int.pos_of_mul_pos_right t p

def count (n : Nat) (rs : System) (f : FormCNF) : Int :=
  ((2:Int)^n*zeroMode n rs f)/((2:Int)^(rs.length+degree f))

theorem count_exact {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    count n rs f=Int.ofNat (countForms n rs f) := by
  unfold count
  rw [zero_mode_exact hr hf]
  have hn : (2:Int)^(rs.length+degree f)≠0 :=
    Int.ne_of_gt (Int.pow_pos (show (0:Int)<2 by decide))
  exact Int.mul_ediv_cancel_left _ hn

end PvsNP.CNF.Affine.Fourier
