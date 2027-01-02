import PvsNP.BooleanPCExtensionGate
import PvsNP.BooleanPCTraceSize
import PvsNP.BooleanPCMultiply

/-! Sparse chronological multiplication. Previously recorded rows are
reused by membership rather than unfolded into derivation trees. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

theorem full_cap_of_fits {n : Nat} {p : Poly} (fit : Fits n p) :
    degreeOK n n p=true := degreeOK_iff.mpr
  ⟨fit,fun t ht => (fit t ht) ▸ weight_le t.1⟩

theorem sparse_append (xs ys : List Poly) :
    sparseSize (xs++ys)=sparseSize xs+sparseSize ys := by
  simp [sparseSize,List.sum_append]

theorem sparse_singleton (p : Poly) : sparseSize [p]=p.length := by simp [sparseSize]

theorem reduce_full_cap {n : Nat} {p : Poly} (fit : Fits n p) :
    degreeOK n n (reduce p)=true := full_cap_of_fits (fits_reduce fit)

theorem negative_product_length (n i : Nat) (p : Poly) :
    (product n p ⟨i,false⟩).length≤p.length := by
  have e := reduction_length_le (mul p (literalFalse n ⟨i,false⟩))
  rwa [Refutation.mul_length,show (literalFalse n ⟨i,false⟩).length=1 from rfl,Nat.mul_one] at e

theorem extend_mask_nil (n offset : Nat) (bd : offset≤n) :
    extendMask n offset []=List.replicate n false := by
  simp [extendMask,List.replicate_append_replicate,Nat.add_sub_of_le bd]

/-- Appends at most one row per active bit (bounded by the mask
length), each no longer than the already stored multiplicand. -/
theorem Chronological.monomial_extension {n : Nat} {inputs rows : List Poly}
    {p : Poly} (h : Chronological n n inputs rows) (hp : p∈rows)
    (offset : Nat) (s : Bits) (bd : offset+s.length≤n) :
    ∃ tail r, Chronological n n inputs (rows++tail) ∧
      r∈rows++tail ∧ r.length≤p.length ∧ tail.length≤s.length ∧
      sparseSize tail≤s.length*p.length ∧
      ∀ a : Bits,a.length=n →
        odd (eval a r)=(odd (eval a p) && contained (extendMask n offset s) a) := by
  induction s generalizing offset rows p with
  | nil =>
    refine ⟨[],p,by simpa using h,by simpa using hp,Nat.le_refl _,by simp,by simp [sparseSize],?_⟩
    intro a al
    rw [extend_mask_nil n offset (by simpa using bd),←al,contained_zero]
    simp
  | cons b s ih =>
    have bound : offset+1+s.length≤n := by simp at bd; omega
    cases b
    ·
      obtain ⟨tail,r,hr,mem,len,count,size,ev⟩ := ih h hp (offset+1) bound
      refine ⟨tail,r,hr,mem,len,by simp; omega,?_ ,?_⟩
      · exact Nat.le_trans size (Nat.mul_le_mul_right _ (by simp))
      · intro a al
        rw [ev a al,contained_extend_step al bound false]
        simp
    ·
      let q := product n p ⟨offset,false⟩
      have off : offset<n := by omega
      have pf := degreeOK_fits (h.cap p hp)
      have qf : degreeOK n n q=true :=
        reduce_full_cap (fits_mul pf (fits_literal _ _))
      have hq : Chronological n n inputs (rows++[q]) :=
        .snoc h (.multiply hp off (fun _ _ => rfl)) qf (normal_reduce _)
      obtain ⟨tail,r,hr,mem,len,count,size,ev⟩ :=
        ih hq (by simp : q∈rows++[q]) (offset+1) bound
      have qlen : q.length≤p.length := negative_product_length n offset p
      refine ⟨[q]++tail,r,by simpa [List.append_assoc] using hr,
        by simpa [List.append_assoc] using mem,Nat.le_trans len qlen,by simp; omega,?_,?_⟩
      · rw [sparse_append,sparse_singleton,List.length_cons,Nat.add_mul,Nat.one_mul]
        have t := Nat.le_trans size (Nat.mul_le_mul_left s.length qlen)
        omega
      · intro a al
        rw [ev a al,contained_extend_step al bound true]
        change (odd (eval a (product n p ⟨offset,false⟩)) && _)=_
        rw [eval_product_odd pf al off]
        have e : litSat a ⟨offset,false⟩= !(value a offset) := by simp [litSat,value]
        rw [e]
        cases odd (eval a p) <;> cases value a offset <;>
          cases contained (extendMask n (offset+1) s) a <;> rfl

theorem odd_monomial_eval (a s : Bits) :
    odd (eval a (monomial s))=contained s a := by
  cases e : contained s a <;> simp [monomial,eval,e,indicator,odd]

/-- The exact normalized product by a single monomial is present as a
stored row, including the empty support (multiplication by one). -/
theorem Chronological.append_monomial {n : Nat} {inputs rows : List Poly}
    {p : Poly} (h : Chronological n n inputs rows) (hp : p∈rows)
    {s : Bits} (sl : s.length=n) :
    ∃ tail,Chronological n n inputs (rows++tail) ∧
      reduce (mul p (monomial s))∈rows++tail ∧
      tail.length≤n+1 ∧ sparseSize tail≤(n+1)*p.length := by
  obtain ⟨tail,r,hr,mem,_,count,size,ev⟩ :=
    h.monomial_extension hp 0 s (by simp [sl])
  let z := reduce (mul p (monomial s))
  have pf := degreeOK_fits (h.cap p hp)
  have sf := monomial_fit sl
  have eq : Equivalent n r z := by
    intro a al
    rw [ev a al,odd_reduce,eval_mul (al ▸ pf) (al ▸ sf),odd_mul,odd_monomial_eval]
    simp [extendMask,sl]
  have hz := Chronological.snoc hr (RowRule.copy mem eq)
    (reduce_full_cap (fits_mul pf sf)) (normal_reduce _)
  have zl : z.length≤p.length := by
    have e := reduction_length_le (mul p (monomial s))
    rwa [Refutation.mul_length,show (monomial s).length=1 from rfl,Nat.mul_one] at e
  refine ⟨tail++[z],by simpa [List.append_assoc] using hz,by simp [z],?_,?_⟩
  · simp only [List.length_append,List.length_singleton]
    omega
  · rw [sparse_append,sparse_singleton,Nat.add_mul,Nat.one_mul]
    rw [sl] at size
    omega

theorem normalized_mul_length (p q : Poly) :
    (reduce (mul p q)).length≤p.length*q.length := by
  simpa only [Refutation.mul_length] using reduction_length_le (mul p q)

/-- Product of an already stored row and an arbitrary unit-coefficient
polynomial. The multiplier is not assumed to be a proved row.
The partial sums never contain more than |p|R terms. -/
theorem Chronological.append_polynomial_bounded {n R : Nat} {inputs rows : List Poly}
    {p q : Poly} (h : Chronological n n inputs rows) (hp : p∈rows)
    (qf : Fits n q) (unit : ∀ t∈q,t.2=1) (bound : q.length≤R) :
    ∃ tail,Chronological n n inputs (rows++tail) ∧
      reduce (mul p q)∈rows++tail ∧
      tail.length≤(n+2)*q.length+1 ∧
      sparseSize tail≤q.length*((n+1)*p.length+p.length*R) := by
  induction q generalizing rows with
  | nil =>
    have z : reduce (mul p [])=[] := by
      have e := normalized_mul_length p []
      simp at e
      exact e
    have hz : Chronological n n inputs (rows++[[]]) :=
      .snoc h (.zero (fun _ _ => rfl)) (by simp [degreeOK]) (by simp [NormalRow,Unique])
    refine ⟨[[]],hz,by simp [z],by simp,by simp [sparseSize]⟩
  | cons t ts ih =>
    have tf := qf t (by simp)
    have tu := unit t (by simp)
    have qft : Fits n ts := fun u hu => qf u (by simp [hu])
    have tl : ts.length≤R := by simp at bound; omega
    obtain ⟨tail,hr,mem,cost,size⟩ :=
      ih h hp qft (fun u hu => unit u (by simp [hu])) tl
    obtain ⟨more,hm,mm,mc,ms⟩ :=
      hr.append_monomial (List.mem_append_left _ hp) tf
    let z := reduce (mul p (t::ts))
    have pf := degreeOK_fits (h.cap p hp)
    let left := reduce (mul p (monomial t.1))
    let right := reduce (mul p ts)
    have eq : Equivalent n (reduce (left++right)) z := by
      intro a al
      have ft : Fits a.length (monomial t.1) := monomial_fit (tf.trans al.symm)
      simp only [left,right,z,odd_reduce,eval_append,odd_add]
      rw [eval_mul (al ▸ pf) ft,eval_mul (al ▸ pf) (al ▸ qft),
        eval_mul (al ▸ pf) (al ▸ qf),odd_mul,odd_mul,odd_mul]
      have e : eval a (t::ts)=eval a (monomial t.1)+eval a ts := by
        change t.2*indicator (contained t.1 a)+eval a ts=_
        rw [tu]
        simp [monomial,eval]
      rw [e,odd_add]
      cases odd (eval a p) <;> cases odd (eval a (monomial t.1)) <;>
        cases odd (eval a ts) <;> rfl
    have hz := Chronological.snoc hm
      (RowRule.add mm (List.mem_append_left _ mem) eq)
      (reduce_full_cap (fits_mul pf qf)) (normal_reduce _)
    refine ⟨tail++more++[z],by simpa [List.append_assoc] using hz,by simp [z],?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      rw [Nat.mul_succ (n+2) ts.length]
      omega
    · rw [sparse_append,sparse_append,sparse_singleton,List.length_cons,
        Nat.succ_mul]
      have zl : z.length≤p.length*R :=
        Nat.le_trans (normalized_mul_length p (t::ts)) (Nat.mul_le_mul_left _ bound)
      omega

/-- Reusing the source row costs at most a linear number of stored
rows in multiplier terms and a quadratic sparse monomial budget. -/
theorem Chronological.append_polynomial {n : Nat} {inputs rows : List Poly}
    {p q : Poly} (h : Chronological n n inputs rows) (hp : p∈rows)
    (qf : Fits n q) (unit : ∀ t∈q,t.2=1) :
    ∃ tail,Chronological n n inputs (rows++tail) ∧
      reduce (mul p q)∈rows++tail ∧
      tail.length≤(n+2)*q.length+1 ∧
      sparseSize tail≤q.length*((n+1)*p.length+p.length*q.length) :=
  h.append_polynomial_bounded hp qf unit (Nat.le_refl _)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
