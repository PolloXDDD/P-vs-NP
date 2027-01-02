import PvsNP.BooleanPCExtensionTransfer

/-! Explicit polynomial substitution in the square-free F2 quotient.
A source support is evaluated by multiplying the replacement
polynomials at exactly its occupied coordinates. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open ParityProjection (value)

def wireBits (w : Nat→Poly) (a : Bits) (i : Nat) : Nat→Bits
  | 0 => []
  | m+1 => odd (eval a (w i))::wireBits w a (i+1) m

theorem wire_bits_length (w : Nat→Poly) (a : Bits) (i m : Nat) :
    (wireBits w a i m).length=m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp [wireBits,ih]

theorem wire_bits_value (w : Nat→Poly) (a : Bits) (i m j : Nat) (lt : j<m) :
    value (wireBits w a i m) j=odd (eval a (w (i+j))) := by
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => simp [wireBits,value]
    | succ j =>
      simpa [wireBits,value,Nat.add_assoc,Nat.add_comm 1 j] using ih (i+1) j (by omega)

def maskSub (n : Nat) (w : Nat→Poly) (i : Nat) : Bits→Poly
  | [] => constant n 1
  | b::s => if b then mul (w i) (maskSub n w (i+1) s) else maskSub n w (i+1) s

def termSub (n : Nat) (w : Nat→Poly) (t : Term) : Poly :=
  selectPoly (odd t.2) (maskSub n w 0 t.1)

def polySub (n : Nat) (w : Nat→Poly) (p : Poly) : Poly :=
  reduce (p.flatMap (termSub n w))

theorem mask_sub_cap {n k i : Nat} {w : Nat→Poly} (cap : ∀ j,degreeOK n k (w j)=true)
    (s : Bits) :
    degreeOK n (k*weight s) (maskSub n w i s)=true := by
  induction s generalizing i with
  | nil => exact degree_constant _ _
  | cons b s ih =>
    have tail := ih (i := i+1)
    cases b
    · simpa [maskSub,weight] using tail
    · have bound := mul_cap (cap i) tail
      simpa [maskSub,weight,Nat.mul_add,Nat.add_comm] using bound

theorem term_sub_cap {n k : Nat} {w : Nat→Poly} (cap : ∀ i,degreeOK n k (w i)=true)
    (t : Term) : degreeOK n (k*weight t.1) (termSub n w t)=true :=
  select_cap (mask_sub_cap cap _) _

theorem raw_sub_cap {m n k d : Nat} {w : Nat→Poly} {p : Poly}
    (cap : ∀ i,degreeOK n k (w i)=true) (pc : degreeOK m d p=true) :
    degreeOK n (k*d) (p.flatMap (termSub n w))=true := by
  apply degreeOK_iff.mpr
  constructor
  · intro u hu
    obtain ⟨t,_,mem⟩ := List.mem_flatMap.mp hu
    exact degreeOK_fits (term_sub_cap cap t) u mem
  · intro u hu
    obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp hu
    exact Nat.le_trans ((degreeOK_iff.mp (term_sub_cap cap t)).2 u mem)
      (Nat.mul_le_mul_left k ((degreeOK_iff.mp pc).2 t ht))

theorem poly_sub_cap {m n k d : Nat} {w : Nat→Poly} {p : Poly}
    (cap : ∀ i,degreeOK n k (w i)=true) (pc : degreeOK m d p=true) :
    degreeOK n (k*d) (polySub n w p)=true :=
  cap_reduce (raw_sub_cap cap pc)

theorem mask_sub_eval {n k i : Nat} {w : Nat→Poly} {a : Bits}
    (cap : ∀ j,degreeOK n k (w j)=true) (al : a.length=n) (s : Bits) :
    odd (eval a (maskSub n w i s))=contained s (wireBits w a i s.length) := by
  induction s generalizing i with
  | nil => exact const_eval_odd al
  | cons b s ih =>
    have tail := ih (i := i+1)
    cases b
    · simpa [maskSub,wireBits,contained] using tail
    · change odd (eval a (mul (w i) (maskSub n w (i+1) s)))=_
      have mf : Fits n (maskSub n w (i+1) s) := degreeOK_fits (mask_sub_cap cap s)
      rw [eval_mul (al ▸ degreeOK_fits (cap i)) (al ▸ mf),odd_mul,tail]
      simp [wireBits,contained]

theorem term_sub_eval {m n k : Nat} {w : Nat→Poly} {a : Bits}
    (cap : ∀ j,degreeOK n k (w j)=true) (al : a.length=n) {t : Term} (tl : t.1.length=m) :
    odd (eval a (termSub n w t))=
      odd (t.2*indicator (contained t.1 (wireBits w a 0 m))) := by
  rw [termSub,select_eval,mask_sub_eval cap al,tl,odd_mul]
  cases contained t.1 (wireBits w a 0 m) <;> simp [indicator,odd_zero,odd_one]

theorem raw_sub_eval {m n k : Nat} {w : Nat→Poly} {a : Bits} {p : Poly}
    (cap : ∀ j,degreeOK n k (w j)=true) (al : a.length=n) (pf : Fits m p) :
    odd (eval a (p.flatMap (termSub n w)))=odd (eval (wireBits w a 0 m) p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change odd (eval a (termSub n w t++ts.flatMap (termSub n w)))=
      odd (t.2*indicator (contained t.1 (wireBits w a 0 m))+eval (wireBits w a 0 m) ts)
    rw [eval_append,odd_add,odd_add,term_sub_eval cap al (pf t (by simp)),
      ih (fun u hu => pf u (by simp [hu]))]

theorem poly_sub_eval {m n k : Nat} {w : Nat→Poly} {a : Bits} {p : Poly}
    (cap : ∀ j,degreeOK n k (w j)=true) (al : a.length=n) (pf : Fits m p) :
    odd (eval a (polySub n w p))=odd (eval (wireBits w a 0 m) p) := by
  rw [polySub,odd_reduce,raw_sub_eval cap al pf]

theorem poly_sub_equiv {m n k : Nat} {w : Nat→Poly} {p q : Poly}
    (cap : ∀ j,degreeOK n k (w j)=true) (pf : Fits m p) (qf : Fits m q)
    (eq : Equivalent m p q) :
    Equivalent n (polySub n w p) (polySub n w q) := by
  intro a al
  rw [poly_sub_eval cap al pf,poly_sub_eval cap al qf]
  exact eq _ (wire_bits_length _ _ _ _)

theorem poly_sub_add {m n k : Nat} {w : Nat→Poly} {p q : Poly}
    (cap : ∀ j,degreeOK n k (w j)=true) (pf : Fits m p) (qf : Fits m q) :
    Equivalent n (reduce (polySub n w p++polySub n w q)) (polySub n w (reduce (p++q))) := by
  intro a al
  rw [odd_reduce,eval_append,odd_add,poly_sub_eval cap al pf,poly_sub_eval cap al qf,
    poly_sub_eval cap al (fits_reduce (fits_append' pf qf)),odd_reduce,eval_append,odd_add]

theorem poly_sub_constant {m n k : Nat} {w : Nat→Poly}
    (cap : ∀ j,degreeOK n k (w j)=true) :
    Equivalent n (polySub n w (constant m 1)) (constant n 1) := by
  intro a al
  rw [poly_sub_eval cap al (fits_constant m 1),const_eval_odd (wire_bits_length _ _ _ _),const_eval_odd al]

/-- Substitute a literal-falsity multiplier and normalize its integer
coefficients to unit F2 coefficients. -/
def wireLiteral (n : Nat) (w : Nat→Poly) (l : Literal) : Poly :=
  reduce (if l.positive then constant n 1++w l.index else w l.index)

theorem wire_literal_cap {n k : Nat} {w : Nat→Poly}
    (cap : ∀ j,degreeOK n k (w j)=true) (l : Literal) :
    degreeOK n k (wireLiteral n w l)=true := by
  apply cap_reduce
  split
  · exact cap_append (degree_constant _ _) (cap _)
  · exact cap _

theorem wire_literal_eval {m n : Nat} {w : Nat→Poly} {a : Bits}
    (al : a.length=n) {l : Literal} (hl : l.index<m) :
    odd (eval a (wireLiteral n w l))= !litSat (wireBits w a 0 m) l := by
  have v : value (wireBits w a 0 m) l.index=odd (eval a (w l.index)) := by
    simpa using wire_bits_value w a 0 m l.index hl
  unfold wireLiteral
  rw [odd_reduce]
  change _= !(value (wireBits w a 0 m) l.index==l.positive)
  rw [v]
  cases h : l.positive <;> simp [eval_append,odd_add,const_eval_odd al]
  all_goals cases odd (eval a (w l.index)) <;> rfl

theorem poly_sub_product {m n k : Nat} {w : Nat→Poly} {p : Poly} {l : Literal}
    (cap : ∀ j,degreeOK n k (w j)=true) (pf : Fits m p) (hl : l.index<m) :
    Equivalent n (mul (polySub n w p) (wireLiteral n w l)) (polySub n w (product m p l)) := by
  intro a al
  have pc : Fits n (polySub n w p) := fits_reduce (by
    intro t ht
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp ht
    exact degreeOK_fits (term_sub_cap cap u) t hu)
  have qc : Fits n (wireLiteral n w l) := degreeOK_fits (wire_literal_cap cap l)
  have prodFit : Fits m (product m p l) := fits_reduce (fits_mul pf (fits_literal m l))
  rw [eval_mul (al ▸ pc) (al ▸ qc),odd_mul,
    poly_sub_eval cap al pf,wire_literal_eval al hl,
    poly_sub_eval cap al prodFit,
    eval_product_odd pf (wire_bits_length _ _ _ _) hl]

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
