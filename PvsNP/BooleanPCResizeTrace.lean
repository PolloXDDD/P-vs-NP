import PvsNP.BooleanPCResize

/-! A refuting trace can be transported between ambient dimensions
without copying rows or enlarging the sparse count. In particular,
extra unused variables do not circumvent the sparse lower bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

def resizeRows (n : Nat) (rows : List Poly) : List Poly :=
  rows.map (resizePoly n)

theorem resize_size_le (n : Nat) (rows : List Poly) :
    sparseSize (resizeRows n rows)≤sparseSize rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have h := resize_length_le n p
    simp only [sparseSize,resizeRows,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem resize_lit_eval (a : Bits) {m : Nat} {l : Literal} (hl : l.index<m) :
    litSat (resizeMask m a) l=litSat a l := by
  change (value (resizeMask m a) l.index==l.positive)=(value a l.index==l.positive)
  rw [resize_value_in a hl]

theorem value_outside (a : Bits) {i : Nat} (hi : a.length≤i) : value a i=false := by
  simp [value,List.getElem?_eq_none hi]

theorem resize_clause_eval {m : Nat} {a : Bits} {c : Clause} (bd : ∀ l∈c,l.index<m) :
    clauseSat (resizeMask m a) c=clauseSat a c := by
  unfold clauseSat
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.any_cons]
    rw [resize_lit_eval a (bd l (by simp)),ih (fun x hx => bd x (by simp [hx]))]

theorem resize_input_equiv {m n : Nat} {c : Clause}
    (bm : ∀ l∈c,l.index<m) (bn : ∀ l∈c,l.index<n) :
    Equivalent n (reduce (clauseFalse n c)) (resizePoly n (reduce (clauseFalse m c))) := by
  intro a al
  rw [resize_eval (fits_reduce (fits_clause_false m c)) al,odd_reduce,odd_reduce]
  have ml := resize_mask_length m a
  have e : eval (resizeMask m a) (clauseFalse m c)=
      DecisionDiagram.Branching.CoverTable.Signed.indicator (!(clauseSat (resizeMask m a) c)) := by
    have h := eval_clause_false (resizeMask m a) c (fun l hl => by rw [ml]; exact bm l hl)
    simpa only [ml] using h
  have e' : eval a (clauseFalse n c)=
      DecisionDiagram.Branching.CoverTable.Signed.indicator (!(clauseSat a c)) := by
    have h := eval_clause_false a c (fun l hl => by rw [al]; exact bn l hl)
    simpa only [al] using h
  rw [e,e',resize_clause_eval bm]

theorem resize_add_equiv {m n : Nat} {p q : Poly} (pf : Fits m p) (qf : Fits m q) :
    Equivalent n (reduce (resizePoly n p++resizePoly n q)) (resizePoly n (reduce (p++q))) := by
  have fit : Fits m (p++q) := fun t ht => (List.mem_append.mp ht).elim (pf t) (qf t)
  intro a al
  rw [odd_reduce,eval_append,odd_add,resize_eval pf al,resize_eval qf al,
    resize_eval (fits_reduce fit) al,odd_reduce,eval_append,odd_add]

theorem resize_product_equiv {m n : Nat} {p : Poly} {l : Literal}
    (pf : Fits m p) (hl : l.index<m) (hn : l.index<n) :
    Equivalent n (product n (resizePoly n p) l) (resizePoly n (product m p l)) := by
  intro a al
  rw [eval_product_odd (resize_fit n p) al hn,resize_eval pf al,
    resize_eval (p := product m p l) (fits_reduce (fits_mul pf (fits_literal _ _))) al,
    eval_product_odd pf (resize_mask_length m a) hl,resize_lit_eval a hl]

theorem resize_product_outside {m n : Nat} {p : Poly} {l : Literal}
    (pf : Fits m p) (hl : l.index<m) (hn : n≤l.index) :
    Equivalent n (if l.positive then resizePoly n p else []) (resizePoly n (product m p l)) := by
  intro a al
  rw [resize_eval (p := product m p l) (fits_reduce (fits_mul pf (fits_literal _ _))) al,
    eval_product_odd pf (resize_mask_length m a) hl,resize_lit_eval a hl]
  have zero := value_outside a (by omega : a.length≤l.index)
  have sign : litSat a l= !l.positive := by
    change (value a l.index==l.positive)= !l.positive
    rw [zero]
    cases l.positive <;> rfl
  rw [sign]
  cases s : l.positive <;> simp [resize_eval pf al,eval,odd_zero]

theorem RowRule.resize {m n : Nat} {f : Formula} {rows : List Poly} {r : Poly}
    (rule : RowRule m (polynomialInputs m f) rows r)
    (rf : Fits m r) (prior : ∀ p∈rows,Fits m p)
    (bm : BooleanPolynomial.Bounded m f) (bn : BooleanPolynomial.Bounded n f) :
    RowRule n (polynomialInputs n f) (resizeRows n rows) (resizePoly n r) := by
  cases rule with
  | zero eq =>
    exact .zero (resize_equiv (by simp [Fits]) rf eq)
  | input mem eq =>
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    have e := resize_input_equiv (bm c hc) (bn c hc)
    have e' := resize_equiv (n := n) (fits_reduce (fits_clause_false _ _)) rf eq
    exact .input (List.mem_map.mpr ⟨c,hc,rfl⟩) (fun a al => (e a al).trans (e' a al))
  | copy mem eq =>
    exact .copy (List.mem_map.mpr ⟨_,mem,rfl⟩) (resize_equiv (prior _ mem) rf eq)
  | add mp mq eq =>
    have pf := prior _ mp
    have qf := prior _ mq
    have fit : Fits m (_++_) := fun t ht => (List.mem_append.mp ht).elim (pf t) (qf t)
    have e := resize_add_equiv (n := n) pf qf
    have e' := resize_equiv (n := n) (fits_reduce fit) rf eq
    exact .add (List.mem_map.mpr ⟨_,mp,rfl⟩) (List.mem_map.mpr ⟨_,mq,rfl⟩)
      (fun a al => (e a al).trans (e' a al))
  | multiply mem hl eq =>
    rename_i p l
    have pf := prior _ mem
    have e' := resize_equiv (n := n) (fits_reduce (fits_mul pf (fits_literal _ _))) rf eq
    by_cases hn : l.index<n
    · have e := resize_product_equiv pf hl hn
      exact .multiply (List.mem_map.mpr ⟨_,mem,rfl⟩) hn (fun a al => (e a al).trans (e' a al))
    · have e := resize_product_outside (n := n) pf hl (by omega : n≤l.index)
      cases s : l.positive
      · apply RowRule.zero
        intro a al
        apply Eq.trans _ (e' a al)
        simpa [s,product] using e a al
      · apply RowRule.copy (p := resizePoly n p) (List.mem_map.mpr ⟨_,mem,rfl⟩)
        intro a al
        apply Eq.trans _ (e' a al)
        simpa [s,product] using e a al

theorem Chronological.resize {m n d : Nat} {f : Formula} {rows : List Poly}
    (h : Chronological m d (polynomialInputs m f) rows)
    (bm : BooleanPolynomial.Bounded m f) (bn : BooleanPolynomial.Bounded n f) :
    Chronological n n (polynomialInputs n f) (resizeRows n rows) := by
  induction h with
  | nil => exact .nil
  | snoc prior rule cap _ ih =>
    simp only [resizeRows,List.map_append,List.map_cons,List.map_nil]
    exact .snoc ih (rule.resize (degreeOK_fits cap)
      (fun p hp => degreeOK_fits (prior.cap p hp)) bm bn)
      (fits_full (resize_fit _ _)) (normal_reduce _)

theorem RefutingTrace.resize {m n d : Nat} {f : Formula} {rows : List Poly}
    (h : RefutingTrace m d (polynomialInputs m f) rows)
    (bm : BooleanPolynomial.Bounded m f) (bn : BooleanPolynomial.Bounded n f) :
    RefutingTrace n n (polynomialInputs n f) (resizeRows n rows) :=
  ⟨h.1.resize bm bn,List.mem_map.mpr ⟨constant m 1,h.2,resize_constant m n⟩⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
