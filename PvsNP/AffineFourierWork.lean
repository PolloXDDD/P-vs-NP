import PvsNP.AffineFourierCache

/-! Charge raw products and list-key comparisons explicitly. This is
not yet a multitape-machine time bound: Gaussian and bit costs are
separate. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Term Poly addTerm merge normalize)

theorem length_addTerm (t : Term) (p : Poly) : (addTerm t p).length≤p.length+1 := by
  induction p with
  | nil => simp [addTerm]
  | cons u us ih => unfold addTerm; split <;> simp only [List.length_cons] <;> omega

theorem length_merge (p : Poly) : (merge p).length≤p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have h := length_addTerm t (merge ts)
    simp only [merge,List.length_cons]
    omega

theorem length_normalize (p : Poly) : (normalize p).length≤p.length :=
  Nat.le_trans (List.length_filter_le _ _) (length_merge _)

theorem raw_mul_length (p q : Poly) : (rawMul p q).length=p.length*q.length := by
  induction p with
  | nil => simp [rawMul]
  | cons t ts ih =>
    change (q.map (mulTerm t)++rawMul ts q).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem row_length (n : Nat) (r : Row) : (rowNumerator n r).length≤2 :=
  length_normalize _

theorem row_product_length (n : Nat) (rs : System) : (rowProduct n rs).length≤2^rs.length := by
  induction rs with
  | nil => simp [rowProduct,BooleanPolynomial.constant]
  | cons r rs ih =>
    have b := length_normalize (rawMul (rowNumerator n r) (rowProduct n rs))
    change (rowProduct n (r::rs)).length≤_
    rw [rowProduct]
    apply Nat.le_trans b
    rw [raw_mul_length,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^rs.length) 2]
    exact Nat.mul_le_mul (row_length n r) ih

theorem clause_length (n : Nat) (c : List FormLiteral) : (clauseNumerator n c).length≤2^c.length+1 := by
  apply Nat.le_trans (length_normalize _)
  change (BooleanPolynomial.constant n ((2:Int)^c.length)++BooleanPolynomial.neg (rowProduct n (falseRows c))).length≤_
  simp only [List.length_append,BooleanPolynomial.constant,List.length_cons,List.length_nil,
    BooleanPolynomial.neg,List.length_map]
  have h := row_product_length n (falseRows c)
  have e : (falseRows c).length=c.length := by simp [falseRows]
  rw [e] at h
  omega

theorem cut_raw_length {n : Nat} {rs : System} {before after : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) (ha : FormBounded n after)
    (c : List FormLiteral) :
    (rawMul (cutState n rs before after) (clauseNumerator n c)).length≤
      2^cutRank n rs before after*(2^c.length+1) := by
  rw [raw_mul_length]
  exact Nat.mul_le_mul (cut_rank_bound hr hb ha) (clause_length n c)

def insertChecks (t : Term) : Poly → Nat
  | [] => 0
  | u::us => 1+if u.1=t.1 then 0 else insertChecks t us

theorem insert_checks_bound (t : Term) (p : Poly) : insertChecks t p≤p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons u us ih => unfold insertChecks; split <;> simp <;> omega

def mergeChecks : Poly → Nat
  | [] => 0
  | t::ts => mergeChecks ts+insertChecks t (merge ts)

theorem merge_checks_bound (p : Poly) : mergeChecks p≤p.length^2 := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have b := Nat.le_trans (insert_checks_bound t (merge ts)) (length_merge ts)
    have e : (ts.length+1)^2=ts.length^2+2*ts.length+1 := by
      rw [Nat.pow_succ,Nat.pow_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.pow_succ,Nat.pow_one]
      omega
    rw [mergeChecks,List.length_cons,e]
    omega

theorem cut_merge_checks {n : Nat} {rs : System} {before after : FormCNF}
    (hr : Bounded n rs) (hb : FormBounded n before) (ha : FormBounded n after)
    (c : List FormLiteral) :
    mergeChecks (rawMul (cutState n rs before after) (clauseNumerator n c))≤
      (2^cutRank n rs before after*(2^c.length+1))^2 :=
  Nat.le_trans (merge_checks_bound _) (Nat.pow_le_pow_left (cut_raw_length hr hb ha c) 2)

end PvsNP.CNF.Affine.Fourier
