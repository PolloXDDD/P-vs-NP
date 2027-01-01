import PvsNP.BooleanPCDeriveRestriction

/-! Lift a derivation under a literal gate. Multiplication commutes in
the quotient, and the lifted product is legal even when its raw
expansion contains cancellations above the permitted degree. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

theorem gate_cap {n d : Nat} {p : Poly} (pc : degreeOK n d p=true) (g : Literal) :
    degreeOK n (d+1) (product n p g)=true :=
  cap_reduce (product_degree pc g)

theorem Derivable.gate {n d : Nat} {inputs other : List Poly} {p : Poly}
    (h : Derivable n d inputs p) {g : Literal} (hg : g.index<n)
    (premises : ∀ q∈inputs,degreeOK n d q=true →
      Derivable n (d+1) other (product n q g)) :
    Derivable n (d+1) other (product n p g) := by
  induction h with
  | zero => exact .zero
  | input mem cap => exact premises _ mem cap
  | add hp hq ip iq =>
    rename_i p q
    have pc := degreeOK_fits hp.cap
    have qc := degreeOK_fits hq.cap
    have pf : Fits n (reduce (p++q)) := fits_reduce (fun t ht =>
      (List.mem_append.mp ht).elim (pc t) (qc t))
    refine .equiv (.add ip iq) (gate_cap (cap_reduce (cap_append hp.cap hq.cap)) g) ?_
    intro a al
    rw [odd_reduce,eval_append,odd_add,eval_product_odd pc al hg,
      eval_product_odd qc al hg,eval_product_odd pf al hg,odd_reduce,eval_append,odd_add]
    cases odd (eval a p) <;> cases odd (eval a q) <;> cases litSat a g <;> rfl
  | multiply hp hl cap ip =>
    rename_i p l
    have pf := degreeOK_fits hp.cap
    have gf := degreeOK_fits (gate_cap hp.cap g)
    have lf := degreeOK_fits cap
    have target := gate_cap cap g
    have eq : Equivalent n (product n (product n p g) l) (product n (product n p l) g) := by
      intro a al
      rw [eval_product_odd gf al hl,eval_product_odd lf al hg,
        eval_product_odd pf al hg,eval_product_odd pf al hl]
      cases odd (eval a p) <;> cases litSat a l <;> cases litSat a g <;> rfl
    have legal := degree_of_equiv (fits_mul gf (fits_literal _ _)) (degreeOK_fits target)
      (fun a al => (odd_reduce a _).symm.trans (eq a al)) target
    exact .equiv (.multiply ip hl legal) target eq
  | equiv hp cap eq ip =>
    exact .equiv ip (gate_cap cap g) (fun a al => by
      rw [eval_product_odd (degreeOK_fits hp.cap) al hg,
        eval_product_odd (degreeOK_fits cap) al hg,eq a al])

theorem restrict_gate_equiv {n d : Nat} {p : Poly} (pc : degreeOK n d p=true)
    {i : Nat} (hi : i<n) (b : Bool) :
    Equivalent n (product n p ⟨i,!b⟩) (product n (restricted i b p) ⟨i,!b⟩) := by
  intro a al
  rw [eval_product_odd (degreeOK_fits pc) al hi,
    eval_product_odd (degreeOK_fits (restricted_cap pc i b)) al hi,
    restricted_eval (degreeOK_fits pc) al hi]
  by_cases e : value a i=b
  · have set : a.set i b=a := by
      have il : i<a.length := by omega
      have ex : a[i]=b := by simpa [value,List.getElem?_eq_getElem il] using e
      rw [←ex,List.set_getElem_self]
    rw [set]
  · have same : litSat a ⟨i,!b⟩=true := by
      change (value a i== !b)=true
      cases b <;> cases v : value a i <;> simp_all
    rw [same]
    simp

theorem restricted_lift {n d : Nat} {inputs : List Poly} {p : Poly} {i : Nat} {b : Bool}
    (h : Derivable n d (restrictedInputs i b inputs) p)
    (premises : ∀ q∈inputs,degreeOK n d q=true) (hi : i<n) :
    Derivable n (d+1) inputs (product n p ⟨i,!b⟩) := by
  apply h.gate hi
  intro q hq _
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  have cap := premises v hv
  have old : Derivable n (d+1) inputs v := .input hv (cap_mono cap (by omega))
  exact .equiv (.multiply old hi (gate_cap cap _))
    (gate_cap (restricted_cap cap i b) _) (restrict_gate_equiv cap hi b)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
