import PvsNP.BooleanPCDerivable

/-! A normalized restriction is a homomorphism of the Boolean quotient.
Restricting a proof never increases its degree; a multiplier on the
fixed coordinate becomes either zero or the identity. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def restricted (i : Nat) (b : Bool) (p : Poly) : Poly := reduce (restrictPoly i b p)
def restrictedInputs (i : Nat) (b : Bool) (ps : List Poly) : List Poly :=
  ps.map (restricted i b)

theorem restricted_cap {n d : Nat} {p : Poly} (h : degreeOK n d p=true)
    (i : Nat) (b : Bool) : degreeOK n d (restricted i b p)=true :=
  cap_reduce (restrict_cap h i b)

theorem restricted_eval {n : Nat} {p : Poly} {a : Bits} (fit : Fits n p)
    (al : a.length=n) {i : Nat} (hi : i<n) (b : Bool) :
    odd (eval a (restricted i b p))=odd (eval (a.set i b) p) := by
  rw [restricted,odd_reduce,eval_restrict fit al hi]

theorem restricted_equiv {n : Nat} {p q : Poly} (pf : Fits n p) (qf : Fits n q)
    (eq : Equivalent n p q) {i : Nat} (hi : i<n) (b : Bool) :
    Equivalent n (restricted i b p) (restricted i b q) := by
  intro a al
  rw [restricted_eval pf al hi,restricted_eval qf al hi]
  exact eq _ (List.length_set.trans al)

theorem restricted_add {n : Nat} {p q : Poly} (pf : Fits n p) (qf : Fits n q)
    {i : Nat} (hi : i<n) (b : Bool) :
    Equivalent n (reduce (restricted i b p++restricted i b q))
      (restricted i b (reduce (p++q))) := by
  have fit : Fits n (p++q) := fun t ht => (List.mem_append.mp ht).elim (pf t) (qf t)
  intro a al
  rw [odd_reduce,eval_append,odd_add,restricted_eval pf al hi,
    restricted_eval qf al hi,restricted_eval (fits_reduce fit) al hi,
    odd_reduce,eval_append,odd_add]

theorem eval_product_odd {n : Nat} {p : Poly} {a : Bits} (pf : Fits n p)
    (al : a.length=n) {l : Literal} (hl : l.index<n) :
    odd (eval a (product n p l))= (odd (eval a p) && !litSat a l) := by
  subst n
  rw [product,odd_reduce,eval_mul pf (fits_literal _ _),odd_mul,eval_literal_false a l hl]
  cases litSat a l <;> simp [indicator,odd_zero,odd_one]

theorem litsat_set_other (a : Bits) {i : Nat} {l : Literal} (ne : i≠l.index)
    (b : Bool) : litSat (a.set i b) l=litSat a l := by
  unfold litSat
  rw [List.getElem?_set_ne ne]

theorem litsat_set_self (a : Bits) {i : Nat} (hi : i<a.length) (b s : Bool) :
    litSat (a.set i b) ⟨i,s⟩=(b==s) := by
  simp [litSat,List.getElem?_set_self hi]

theorem restricted_product_other {n d : Nat} {p : Poly} {l : Literal}
    (pc : degreeOK n d p=true) (cap : degreeOK n d (product n p l)=true)
    {i : Nat} (hi : i<n) (hl : l.index<n) (ne : i≠l.index) (b : Bool) :
    degreeOK n d (product n (restricted i b p) l)=true ∧
      Equivalent n (product n (restricted i b p) l) (restricted i b (product n p l)) := by
  have fit := degreeOK_fits (restricted_cap pc i b)
  have rp := restricted_cap cap i b
  have eq : Equivalent n (product n (restricted i b p) l) (restricted i b (product n p l)) := by
    intro a al
    rw [eval_product_odd fit al hl,restricted_eval (degreeOK_fits pc) al hi,
      restricted_eval (degreeOK_fits cap) al hi,
      eval_product_odd (degreeOK_fits pc) (List.length_set.trans al) hl,
      litsat_set_other a ne]
  exact ⟨degree_of_equiv (fits_mul fit (fits_literal _ _)) (degreeOK_fits rp)
    (fun a al => (odd_reduce a _).symm.trans (eq a al)) rp,eq⟩

theorem restricted_product_self {n d : Nat} {p : Poly} {i : Nat}
    (pc : degreeOK n d p=true) (hi : i<n) (b s : Bool)
    (cap : degreeOK n d (product n p ⟨i,s⟩)=true) :
    Equivalent n (if b==s then [] else restricted i b p)
      (restricted i b (product n p ⟨i,s⟩)) := by
  intro a al
  rw [restricted_eval (degreeOK_fits cap) al hi,
    eval_product_odd (degreeOK_fits pc) (List.length_set.trans al) hi,
    litsat_set_self a (by omega)]
  cases b <;> cases s <;> simp [restricted_eval (degreeOK_fits pc) al hi,eval,odd_zero]

theorem Derivable.restrict {n d : Nat} {inputs : List Poly} {p : Poly}
    (h : Derivable n d inputs p) {i : Nat} (hi : i<n) (b : Bool) :
    Derivable n d (restrictedInputs i b inputs) (restricted i b p) := by
  induction h with
  | zero => exact .zero
  | input mem cap =>
    exact .input (List.mem_map.mpr ⟨_,mem,rfl⟩) (restricted_cap cap i b)
  | add hp hq ip iq =>
    exact .equiv (.add ip iq) (restricted_cap (cap_reduce (cap_append hp.cap hq.cap)) i b)
      (restricted_add (degreeOK_fits hp.cap) (degreeOK_fits hq.cap) hi b)
  | multiply hp hl cap ip =>
    rename_i p l
    by_cases ne : i≠l.index
    · obtain ⟨ok,eq⟩ := restricted_product_other hp.cap cap hi hl ne b
      exact .equiv (.multiply ip hl ok) (restricted_cap cap i b) eq
    · rcases l with ⟨j,s⟩
      simp only at ne
      have e : i=j := Classical.byContradiction ne
      subst j
      have eq := restricted_product_self hp.cap hi b s cap
      have prior : Derivable n d (restrictedInputs i b inputs) (if b==s then [] else restricted i b p) := by
        split
        · exact .zero
        · exact ip
      exact .equiv prior (restricted_cap cap i b) eq
  | equiv hp cap eq ip =>
    exact .equiv ip (restricted_cap cap i b)
      (restricted_equiv (degreeOK_fits hp.cap) (degreeOK_fits cap) eq hi b)

theorem restricted_refutation {n d : Nat} {inputs : List Poly}
    (h : Derivable n d inputs (constant n 1)) {i : Nat} (hi : i<n) (b : Bool) :
    Derivable n d (restrictedInputs i b inputs) (constant n 1) := by
  apply Derivable.equiv (h.restrict hi b) (degree_constant n d)
  intro a al
  rw [restricted_eval (fits_constant n 1) al hi]
  have sl : (a.set i b).length=n := List.length_set.trans al
  rw [←sl,eval_constant]
  rw [List.length_set,eval_constant]

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
