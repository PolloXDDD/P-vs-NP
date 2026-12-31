import PvsNP.AffineFourierCuts

/-! A bit-size bound for every retained coefficient and every raw
convolution. Pruning and normalization never increase l1 mass. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Term Poly constant neg sub normalize addTerm merge)

def mass : Poly → Nat
  | [] => 0
  | t::ts => t.2.natAbs+mass ts

theorem mass_append (p q : Poly) : mass (p++q)=mass p+mass q := by
  induction p with
  | nil => simp [mass]
  | cons t ts ih => simp only [List.cons_append,mass,ih]; omega

theorem insert_mass (t : Term) (p : Poly) : mass (addTerm t p)≤t.2.natAbs+mass p := by
  induction p with
  | nil => simp [addTerm,mass]
  | cons u us ih =>
    unfold addTerm
    split
    · simp only [mass]
      have h := Int.natAbs_add_le u.2 t.2
      omega
    · simp only [mass]
      omega

theorem merge_mass (p : Poly) : mass (merge p)≤mass p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have h := insert_mass t (merge ts)
    simp only [merge,mass]
    omega

theorem filter_mass (p : Poly) (b : Term → Bool) : mass (p.filter b)≤mass p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons t ts ih => cases e : b t <;> simp [e,mass] <;> omega

theorem normalize_mass (p : Poly) : mass (normalize p)≤mass p :=
  Nat.le_trans (filter_mass _ _) (merge_mass _)

theorem prune_mass (b : Bits → Bool) (p : Poly) : mass (prune b p)≤mass p :=
  filter_mass p _

theorem neg_mass (p : Poly) : mass (neg p)=mass p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change (-t.2).natAbs+mass (neg ts)=_
    rw [ih,Int.natAbs_neg]
    rfl

theorem sub_mass (p q : Poly) : mass (sub p q)=mass p+mass q := by
  rw [sub,mass_append,neg_mass]

theorem term_mul_mass (t : Term) (q : Poly) :
    mass (q.map (mulTerm t))=t.2.natAbs*mass q := by
  induction q with
  | nil => simp [mass]
  | cons u us ih =>
    change (t.2*u.2).natAbs+mass (us.map (mulTerm t))=_
    rw [Int.natAbs_mul,ih,mass,Nat.mul_add]

theorem raw_mul_mass (p q : Poly) : mass (rawMul p q)=mass p*mass q := by
  induction p with
  | nil => simp [rawMul,mass]
  | cons t ts ih =>
    change mass (q.map (mulTerm t)++rawMul ts q)=_
    rw [mass_append,term_mul_mass,ih,mass,Nat.add_mul]

theorem mul_mass (p q : Poly) : mass (mul p q)≤mass p*mass q := by
  unfold mul
  rw [←raw_mul_mass]
  exact normalize_mass _

theorem mass_constant (n : Nat) (c : Int) : mass (constant n c)=c.natAbs := by simp [constant,mass]

theorem row_mass (n : Nat) (r : Row) : mass (rowNumerator n r)≤2 := by
  apply Nat.le_trans (normalize_mass _)
  cases r.2 <;> simp [mass,phase]

theorem row_product_mass (n : Nat) (rs : System) : mass (rowProduct n rs)≤2^rs.length := by
  induction rs with
  | nil => simp [rowProduct,mass_constant]
  | cons r rs ih =>
    have q := mul_mass (rowNumerator n r) (rowProduct n rs)
    apply Nat.le_trans q
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm (2^rs.length) 2]
    exact Nat.mul_le_mul (row_mass n r) ih

theorem clause_mass (n : Nat) (c : List FormLiteral) :
    mass (clauseNumerator n c)≤2^(c.length+1) := by
  apply Nat.le_trans (normalize_mass _)
  rw [sub_mass,mass_constant,Int.natAbs_pow]
  have h := row_product_mass n (falseRows c)
  have len : (falseRows c).length=c.length := by simp [falseRows]
  rw [len] at h
  rw [Nat.pow_succ]
  change 2^c.length+mass (rowProduct n (falseRows c))≤2^c.length*2
  omega

theorem step_mass (n : Nat) (c : List FormLiteral) (f : FormCNF) (p : Poly) :
    mass (projectedStep n c f p)≤mass p*2^(c.length+1) := by
  unfold projectedStep
  exact Nat.le_trans (prune_mass _ _) (Nat.le_trans (mul_mass _ _)
    (Nat.mul_le_mul_left _ (clause_mass n c)))

theorem advance_mass (n : Nat) (before after : FormCNF) (p : Poly) :
    mass (advance n after before p)≤mass p*2^(degree before+before.length) := by
  induction before generalizing p with
  | nil => simp [advance,degree]
  | cons c cs ih =>
    apply Nat.le_trans (ih _)
    have b := Nat.mul_le_mul_right (2^(degree cs+cs.length)) (step_mass n c (cs++after) p)
    change _≤mass p*2^((c.length+degree cs)+(cs.length+1))
    have e : c.length+degree cs+(cs.length+1)=(c.length+1)+(degree cs+cs.length) := by omega
    apply Nat.le_trans b
    rw [Nat.mul_assoc,←Nat.pow_add,e]
    exact Nat.le_refl _

theorem cut_mass (n : Nat) (rs : System) (before after : FormCNF) :
    mass (cutState n rs before after)≤2^(rs.length+degree before+before.length) := by
  unfold cutState
  apply Nat.le_trans (advance_mass _ _ _ _)
  have h : mass (startState n rs (before++after))≤2^rs.length :=
    Nat.le_trans (prune_mass _ _) (row_product_mass n rs)
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (by rw [←Nat.pow_add]; exact Nat.le_refl _)

theorem coefficient_le_mass {p : Poly} {t : Term} (h : t∈p) : t.2.natAbs≤mass p := by
  induction p with
  | nil => contradiction
  | cons u us ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [mass]
    · have h := ih hm
      simp only [mass]
      omega

theorem cut_coefficient {n : Nat} {rs : System} {before after : FormCNF} {t : Term}
    (h : t∈cutState n rs before after) :
    t.2.natAbs≤2^(rs.length+degree before+before.length) :=
  Nat.le_trans (coefficient_le_mass h) (cut_mass n rs before after)

theorem raw_cut_mass (n : Nat) (rs : System) (before after : FormCNF) (c : List FormLiteral) :
    mass (rawMul (cutState n rs before after) (clauseNumerator n c))≤
      2^(rs.length+degree before+before.length+c.length+1) := by
  rw [raw_mul_mass]
  have h := Nat.mul_le_mul (cut_mass n rs before after) (clause_mass n c)
  rw [←Nat.pow_add] at h
  simpa [Nat.add_assoc] using h

end PvsNP.CNF.Affine.Fourier
