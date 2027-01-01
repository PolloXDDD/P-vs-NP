import PvsNP.BooleanPCLinearBarrier

/-! Degree-capped derivations from arbitrary polynomial premises. This
auxiliary calculus permits semantically equal capped rows (Boolean quotient
normalization). Its refutations cannot escape the original CNF fixed point. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

inductive Derivable (n d : Nat) (inputs : List Poly) : Poly → Prop
  | zero : Derivable n d inputs []
  | input {p} : p∈inputs → degreeOK n d p=true → Derivable n d inputs p
  | add {p q} : Derivable n d inputs p → Derivable n d inputs q →
      Derivable n d inputs (reduce (p++q))
  | multiply {p l} : Derivable n d inputs p → l.index<n →
      degreeOK n d (product n p l)=true → Derivable n d inputs (product n p l)
  | equiv {p q} : Derivable n d inputs p → degreeOK n d q=true →
      Equivalent n p q → Derivable n d inputs q

theorem Derivable.cap {n d : Nat} {inputs : List Poly} {p : Poly}
    (h : Derivable n d inputs p) : degreeOK n d p=true := by
  induction h with
  | zero => rfl
  | input _ h => exact h
  | add _ _ hp hq => exact cap_reduce (cap_append hp hq)
  | multiply _ _ h _ => exact h
  | equiv _ h _ _ => exact h

theorem Derivable.weaken {n d e : Nat} {inputs : List Poly} {p : Poly}
    (h : Derivable n d inputs p) (le : d≤e) : Derivable n e inputs p := by
  induction h with
  | zero => exact .zero
  | input mem cap => exact .input mem (cap_mono cap le)
  | add _ _ hp hq => exact .add hp hq
  | multiply _ hl cap hp => exact .multiply hp hl (cap_mono cap le)
  | equiv _ cap eq hp => exact .equiv hp (cap_mono cap le) eq

theorem Derivable.substitute {n d : Nat} {inputs other : List Poly} {p : Poly}
    (h : Derivable n d inputs p)
    (premises : ∀ q∈inputs,degreeOK n d q=true → Derivable n d other q) :
    Derivable n d other p := by
  induction h with
  | zero => exact .zero
  | input mem cap => exact premises _ mem cap
  | add _ _ hp hq => exact .add hp hq
  | multiply _ hl cap hp => exact .multiply hp hl cap
  | equiv _ cap eq hp => exact .equiv hp cap eq

theorem Derivable.span {n d : Nat} {inputs ps : List Poly} {p : Poly}
    (h : Derivable n d inputs p) (ok : BasisOK n d ps) (fixed : round n d ps=ps)
    (premises : ∀ q∈inputs,InSpan n d ps q) : InSpan n d ps p := by
  induction h with
  | zero =>
    unfold InSpan
    have eq : coefficients (basis n d) []=List.replicate (basis n d).length false := by
      simp [coefficients,coefficient,odd_zero]
      exact List.map_const'
    rw [eq]
    exact span_zero _ _
  | input mem _ => exact premises _ mem
  | add hp hq ip iq => exact span_add_poly (degreeOK_fits hp.cap) (degreeOK_fits hq.cap) ip iq
  | multiply hp hl cap ih => exact fixed_multiply ok fixed hl hp.cap ih cap
  | equiv hp cap eq ih => exact (in_span_equiv (degreeOK_fits hp.cap) (degreeOK_fits cap) eq).mp ih

def polynomialInputs (n : Nat) (f : Formula) : List Poly :=
  f.map fun c => reduce (clauseFalse n c)

theorem derivable_refutation_detect {n d : Nat} {f : Formula}
    (bd : BooleanPolynomial.Bounded n f) (scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤d)
    (h : Derivable n d (polynomialInputs n f) (constant n 1)) : detect n d f=true := by
  have fin := final_spec (d := d) bd
  have eq : polynomialInputs n f=initial n d f := by
    unfold polynomialInputs initial
    rw [List.filter_eq_self.mpr (fun c hc => decide_eq_true (scope c hc))]
  have inc := h.span fin.1 fin.2.1 (fun q hq => fin.2.2 q (eq ▸ hq))
  exact Bool.and_eq_true_iff.mpr ⟨(Refutation.bounded_check_iff n f).mpr bd,
    (member_exact (vectors_width n d (finalBasis n d f))
      (coefficient_length (basis n d) (constant n 1))).mpr inc⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
