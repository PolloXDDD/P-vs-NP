import PvsNP.BooleanPCGate

/-! Multiplication of a derived row by a polynomial of bounded degree
is derivable with the sum of the two degree bounds. This is a proof
rule derived one variable at a time, not an extra axiom. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open DecisionDiagram.Branching.CoverTable (union)
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

theorem mul_cap {n d e : Nat} {p q : Poly} (pc : degreeOK n d p=true)
    (qc : degreeOK n e q=true) : degreeOK n (d+e) (mul p q)=true := by
  obtain ⟨pf,pw⟩ := degreeOK_iff.mp pc
  obtain ⟨qf,qw⟩ := degreeOK_iff.mp qc
  apply degreeOK_iff.mpr
  refine ⟨fits_mul pf qf,?_⟩
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  have w := weight_union u.1 v.1
  have a := pw u hu
  have b := qw v hv
  change weight (union u.1 v.1)≤d+e
  omega

theorem extend_mask_weight (n offset : Nat) (s : Bits) :
    weight (extendMask n offset s)=weight s := by
  simp [extendMask,weight_append_bits,weight_zero]

theorem extend_monomial_cap {n offset : Nat} {s : Bits} (bd : offset+s.length≤n) :
    degreeOK n (weight s) (monomial (extendMask n offset s))=true := by
  simp [degreeOK,monomial,extend_mask_length bd,extend_mask_weight]

theorem Derivable.monomial_mul_aux {n c D : Nat} {inputs : List Poly} {p : Poly}
    (h : Derivable n D inputs p) (pc : degreeOK n c p=true)
    (offset : Nat) (s : Bits) (bd : offset+s.length≤n) (budget : c+weight s≤D) :
    Derivable n D inputs (mul p (monomial (extendMask n offset s))) := by
  induction s generalizing offset p c with
  | nil =>
    have m : extendMask n offset []=List.replicate n false := by
      have rep (i j : Nat) : List.replicate i false++List.replicate j false=List.replicate (i+j) false := by
        induction i with
        | zero => simp
        | succ i ih => simp [List.replicate_succ,ih,show i+1+j=i+j+1 by omega]
      simp [extendMask,rep]
      omega
    refine .equiv h (cap_mono (mul_cap pc (extend_monomial_cap bd)) budget) ?_
    intro a al
    rw [eval_mul (al ▸ degreeOK_fits pc) (show Fits a.length (monomial (extendMask n offset [])) by rw [al]; exact degreeOK_fits (extend_monomial_cap bd)),m]
    simp [monomial,eval,←al,contained_zero,indicator]
  | cons b s ih =>
    have bound : offset+1+s.length≤n := by simp at bd; omega
    have off : offset<n := by omega
    have pf := degreeOK_fits pc
    have mc := extend_monomial_cap bd
    have tc := extend_monomial_cap bound
    cases b
    · have tail := ih h pc (offset+1) bound (by simpa [weight] using budget)
      have eq : Equivalent n (mul p (monomial (extendMask n (offset+1) s)))
          (mul p (monomial (extendMask n offset (false::s)))) := by
        intro a al
        rw [eval_mul (al ▸ pf) (show Fits a.length (monomial (extendMask n (offset+1) s)) by rw [al]; exact degreeOK_fits tc),
          eval_mul (al ▸ pf) (show Fits a.length (monomial (extendMask n offset (_::s))) by rw [al]; exact degreeOK_fits mc)]
        simp [monomial,eval,contained_extend_step al bound false]
      exact .equiv tail (cap_mono (mul_cap pc mc) budget) eq
    · let l : Literal := ⟨offset,false⟩
      let q := product n p l
      have qc := gate_cap pc l
      have e : c+1+weight s=c+weight (true::s) := by simp [weight,Nat.add_assoc]
      have budget' : c+1+weight s≤D := e ▸ budget
      have hf : Derivable n D inputs q := .multiply h off (cap_mono qc (by omega))
      have tail := ih hf qc (offset+1) bound budget' 
      have eq : Equivalent n (mul q (monomial (extendMask n (offset+1) s)))
          (mul p (monomial (extendMask n offset (true::s)))) := by
        intro a al
        rw [eval_mul (al ▸ degreeOK_fits qc) (show Fits a.length (monomial (extendMask n (offset+1) s)) by rw [al]; exact degreeOK_fits tc),
          eval_mul (al ▸ pf) (show Fits a.length (monomial (extendMask n offset (_::s))) by rw [al]; exact degreeOK_fits mc),odd_mul,odd_mul,
          eval_product_odd pf al off]
        simp only [monomial,eval,Int.one_mul,Int.add_zero,contained_extend_step al bound true,
          Bool.not_true,Bool.false_or]
        have ev : litSat a l= !(value a offset) := by simp [litSat,l,value]
        rw [ev]
        cases odd (eval a p) <;> cases value a offset <;>
          cases contained (extendMask n (offset+1) s) a <;> rfl
      exact .equiv tail (cap_mono (mul_cap pc mc) budget) eq

theorem Derivable.monomial_mul {n c D : Nat} {inputs : List Poly} {p : Poly}
    (h : Derivable n D inputs p) (pc : degreeOK n c p=true) {s : Bits} (sl : s.length=n)
    (budget : c+weight s≤D) : Derivable n D inputs (mul p (monomial s)) := by
  have e := h.monomial_mul_aux pc 0 s (by simp [sl]) budget
  simpa [extendMask,sl] using e

theorem Derivable.poly_mul {n c d D : Nat} {inputs : List Poly} {p q : Poly}
    (h : Derivable n D inputs p) (pc : degreeOK n c p=true) (qc : degreeOK n d q=true)
    (unit : ∀ t∈q,t.2=1) (budget : c+d≤D) : Derivable n D inputs (mul p q) := by
  induction q with
  | nil =>
    have zero : Equivalent n [] (mul p []) := by
      intro a al
      rw [eval_mul (al ▸ degreeOK_fits pc) (by simp [Fits])]
      simp [eval,odd_zero]
    exact .equiv .zero (cap_mono (mul_cap pc qc) budget) zero
  | cons t ts ih =>
    have ⟨fit,cap⟩ := degreeOK_iff.mp qc
    have tl := fit t (by simp)
    have tw := cap t (by simp)
    have coeff := unit t (by simp)
    have ec : t=(t.1,1) := Prod.ext rfl coeff
    have tailcap : degreeOK n d ts=true := degreeOK_iff.mpr
      ⟨fun u hu => fit u (by simp [hu]),fun u hu => cap u (by simp [hu])⟩
    have left := h.monomial_mul pc tl (by omega)
    have right := ih tailcap (fun u hu => unit u (by simp [hu]))
    refine .equiv (.add left right) (cap_mono (mul_cap pc qc) budget) ?_
    intro a al
    have tf : Fits a.length (monomial t.1) := monomial_fit (tl.trans al.symm)
    rw [odd_reduce,eval_append,odd_add,eval_mul (al ▸ degreeOK_fits pc) tf,
      eval_mul (al ▸ degreeOK_fits pc) (al ▸ degreeOK_fits tailcap),
      eval_mul (al ▸ degreeOK_fits pc) (al ▸ fit),odd_mul,odd_mul,odd_mul]
    have e : eval a (t::ts)=eval a (monomial t.1)+eval a ts := by
      change t.2*indicator (contained t.1 a)+eval a ts=_
      rw [coeff]
      simp [monomial,eval]
    rw [e,odd_add]
    cases odd (eval a p) <;> cases odd (eval a (monomial t.1)) <;> cases odd (eval a ts) <;> rfl

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
