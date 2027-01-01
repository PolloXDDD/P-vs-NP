import PvsNP.BooleanClosureHypergraphExamples

/-! Standard square-free PC over F2 uses multiplication by a
variable, not by a negated literal. The latter operation in our
checker is admissible at the *same* normalized degree: the
variable product is the XOR of the old row and the permitted
complement product, so it has no additional high terms. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def variableStep : Step → Bool
  | .multiply _ l => !l.positive
  | _ => true

def variableOnly (ss : List Step) : Bool := ss.all variableStep

def variableVerify (n d : Nat) (f : Formula) (ss : List Step) : Bool :=
  variableOnly ss && Calculus.verify n d f ss

theorem variable_sound {n d : Nat} {f : Formula} {ss : List Step}
    (h : variableVerify n d f ss=true) : ¬ Satisfiable f :=
  Calculus.verify_sound (Bool.and_eq_true_iff.mp h).2

theorem literal_pair_eval (a : Bits) {i : Nat} (hi : i<a.length) :
    odd (eval a (literalFalse a.length ⟨i,false⟩))=
      !(odd (eval a (literalFalse a.length ⟨i,true⟩))) := by
  rw [eval_literal_false a _ hi,eval_literal_false a _ hi]
  unfold litSat
  cases e : a[i]?.getD false <;> rfl

theorem variable_eq_complement_sum {n : Nat} {p : Poly} {i : Nat}
    (hp : Fits n p) (hi : i<n) :
    Equivalent n (mul p (literalFalse n ⟨i,false⟩))
      (p++product n p ⟨i,true⟩) := by
  intro a al
  subst n
  rw [eval_mul hp (fits_literal _ _),odd_mul,literal_pair_eval a hi,
    eval_append,odd_add,product,odd_reduce,eval_mul hp (fits_literal _ _),odd_mul]
  cases odd (eval a p) <;> cases odd (eval a (literalFalse a.length ⟨i,true⟩)) <;> rfl

theorem complement_eq_variable_sum {n : Nat} {p : Poly} {i : Nat}
    (hp : Fits n p) (hi : i<n) :
    Equivalent n (p++product n p ⟨i,false⟩)
      (product n p ⟨i,true⟩) := by
  intro a al
  subst n
  rw [eval_append,odd_add,product,odd_reduce,product,odd_reduce,
    eval_mul hp (fits_literal _ _),eval_mul hp (fits_literal _ _),odd_mul,odd_mul,
    literal_pair_eval a hi]
  cases odd (eval a p) <;> cases odd (eval a (literalFalse a.length ⟨i,true⟩)) <;> rfl

theorem complement_cap {n d : Nat} {p : Poly} {i : Nat} (pc : degreeOK n d p=true)
    (hi : i<n) (cap : degreeOK n d (product n p ⟨i,true⟩)=true) :
    degreeOK n d (product n p ⟨i,false⟩)=true := by
  have fit := degreeOK_fits pc
  have tgt := cap_append pc cap
  exact degree_of_equiv (fits_mul fit (fits_literal _ _)) (degreeOK_fits tgt)
    (variable_eq_complement_sum fit hi) tgt

theorem product_congr {n d : Nat} {p q : Poly} {l : Literal}
    (pc : degreeOK n d p=true) (qc : degreeOK n d q=true)
    (eq : Equivalent n q p) (cap : degreeOK n d (product n p l)=true) :
    degreeOK n d (product n q l)=true ∧
      Equivalent n (product n q l) (product n p l) := by
  have pf := degreeOK_fits pc
  have qf := degreeOK_fits qc
  have e := product_equiv (l := l) qf pf eq
  have e' : Equivalent n (mul q (literalFalse n l)) (product n p l) :=
    fun a al => (e a al).trans (odd_reduce a _).symm
  exact ⟨degree_of_equiv (fits_mul qf (fits_literal _ _)) (degreeOK_fits cap) e' cap,
    fun a al => (odd_reduce a _).trans (e' a al)⟩

theorem add_congr {n d : Nat} {p q p' q' : Poly}
    (pc : degreeOK n d p=true) (qc : degreeOK n d q=true)
    (ep : Equivalent n p p') (eq : Equivalent n q q') :
    degreeOK n d (reduce (p++q))=true ∧ Equivalent n (reduce (p++q)) (reduce (p'++q')) := by
  refine ⟨cap_reduce (cap_append pc qc),?_⟩
  intro a al
  exact (odd_reduce a _).trans ((equiv_append ep eq a al).trans (odd_reduce a _).symm)

/-- A permitted literal multiplication can be replayed by at most
two variable-only instructions. Every actual intermediate row
stays within the input cap, even in cancellation cases. -/
theorem variable_product_replay {n d : Nat} {f : Formula} {rows : List Poly}
    {i : Nat} {p q : Poly} {l : Literal}
    (ref : rows[i]?=some q) (pc : degreeOK n d p=true) (qc : degreeOK n d q=true)
    (eq : Equivalent n q p) (hl : l.index<n)
    (legal : degreeOK n d (product n p l)=true) :
    ∃ (ss : List Step) (out : List Poly) (j : Nat) (r : Poly),
      variableOnly ss=true ∧ ss.length≤2 ∧
      replay n d f ss rows=some out ∧ out[j]?=some r ∧
      degreeOK n d r=true ∧ Equivalent n r (product n p l) := by
  obtain ⟨cap,sem⟩ := product_congr pc qc eq legal
  rcases l with ⟨idx,sign⟩
  cases sign
  · let r := product n q ⟨idx,false⟩
    have next := next_multiply (f := f) ref hl cap
    exact ⟨[.multiply i ⟨idx,false⟩],rows++[r],rows.length,r,rfl,by simp,
      by simp [replay,next,r],by simp,cap,sem⟩
  · let v := product n q ⟨idx,false⟩
    have vc : degreeOK n d v=true := complement_cap qc hl cap
    have mul := next_multiply (f := f) (l := ⟨idx,false⟩) ref hl vc
    have vref : (rows++[v])[rows.length]?=some v := by simp
    let r := reduce (q++v)
    have rc : degreeOK n d r=true := cap_reduce (cap_append qc vc)
    have add := next_add (f := f) (get_append_left (ys := [v]) ref) vref rc
    refine ⟨[.multiply i ⟨idx,false⟩,.add i rows.length],rows++[v]++[r],rows.length+1,r,
      rfl,by simp,?_,?_,rc,?_⟩
    · change (next n d f rows (.multiply i ⟨idx,false⟩) >>= fun p =>
        next n d f (rows++[p]) (.add i rows.length) >>= fun q => some (rows++[p]++[q]))=_
      rw [show next n d f rows (.multiply i ⟨idx,false⟩)=some v from mul]
      change (next n d f (rows++[v]) (.add i rows.length) >>= fun q => some (rows++[v]++[q]))=_
      rw [show next n d f (rows++[v]) (.add i rows.length)=some r from add]
      rfl
    · simp [List.append_assoc]
    · intro a al
      exact (odd_reduce a _).trans ((complement_eq_variable_sum (degreeOK_fits qc) hl a al).trans (sem a al))

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
