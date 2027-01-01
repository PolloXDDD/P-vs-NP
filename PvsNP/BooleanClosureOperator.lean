import PvsNP.BooleanClosurePolynomial

/-! Exact capped closure under one fixed literal multiplier.
Multiplying only individual basis rows is not complete: their
overflow terms can cancel in combinations. Gaussian elimination
on overflow coordinates supplies the missing coefficient masks. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

def products (n : Nat) (ps : List Poly) (l : Literal) : List Poly :=
  ps.map fun p => mul p (literalFalse n l)

def highMatrix (n d : Nat) (ps : List Poly) (l : Literal) : List Bits :=
  (products n ps l).map (coefficients (highBasis n d))

def lowMatrix (n d : Nat) (ps : List Poly) (l : Literal) : List Bits :=
  (products n ps l).map (coefficients (basis n d))

def legalMasks (n d : Nat) (ps : List Poly) (l : Literal) : List Bits :=
  masks (highBasis n d).length (highMatrix n d ps l)

def consequences (n d : Nat) (ps : List Poly) (l : Literal) : List Poly :=
  (legalMasks n d ps l).map fun w => product n (combo w ps) l

theorem high_width (n d : Nat) (ps : List Poly) (l : Literal) :
    Width (highBasis n d).length (highMatrix n d ps l) := by
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  simp [coefficients]

theorem low_width (n d : Nat) (ps : List Poly) (l : Literal) :
    Width (basis n d).length (lowMatrix n d ps l) := by
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  simp [coefficients]

theorem dimensions (n d : Nat) (ps : List Poly) (l : Literal) :
    (highMatrix n d ps l).length=ps.length ∧ (lowMatrix n d ps l).length=ps.length := by
  simp [highMatrix,lowMatrix,products]

theorem product_coefficients (n : Nat) (ps : List Poly) (l : Literal) (w : Bits) (bs : List Bits) :
    coefficients bs (mul (combo w ps) (literalFalse n l))=
      sum bs.length w ((products n ps l).map (coefficients bs)) := by
  rw [mul_combo,combo_coefficients,products]

theorem legal_iff {n d : Nat} {ps : List Poly} {l : Literal}
    (h : ∀ p∈ps,degreeOK n d p=true) (w : Bits) :
    sum (highBasis n d).length w (highMatrix n d ps l)=
      List.replicate (highBasis n d).length false ↔
      degreeOK n d (product n (combo w ps) l)=true := by
  unfold highMatrix
  rw [←product_coefficients n ps l w (highBasis n d)]
  exact high_zero_iff (product_degree (combo_degree h w) l)

theorem consequence_cap {n d : Nat} {ps : List Poly} {l : Literal}
    (h : ∀ p∈ps,degreeOK n d p=true) :
    ∀ q∈consequences n d ps l,degreeOK n d q=true := by
  intro q hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  have z := mask_zero (high_width n d ps l) hw
  exact (legal_iff h w).mp z.2

theorem consequence_count (n d : Nat) (ps : List Poly) (l : Literal) :
    (consequences n d ps l).length≤ps.length := by
  have h := masks_spec (highBasis n d).length (highMatrix n d ps l)
  simpa [consequences,legalMasks,highMatrix,products] using h.2.1

theorem consequence_zero {n d : Nat} {ps : List Poly} {l : Literal}
    {a : Bits} (al : a.length=n) (h : ∀ p∈ps,degreeOK n d p=true)
    (zero : ∀ p∈ps,odd (eval a p)=false) :
    ∀ q∈consequences n d ps l,odd (eval a q)=false := by
  intro q hq
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
  subst n
  unfold product
  rw [odd_reduce,eval_mul (degreeOK_fits (combo_degree h w)) (fits_literal _ _),
    odd_mul,combo_zero zero]
  rfl

theorem product_low {n d : Nat} {ps : List Poly} {l : Literal}
    (h : ∀ p∈ps,degreeOK n d p=true) (w : Bits) :
    coefficients (basis n d) (product n (combo w ps) l)=
      sum (basis n d).length w (lowMatrix n d ps l) := by
  unfold product
  rw [reduce_coefficients (low_len n d)
    (fits_mul (degreeOK_fits (combo_degree h w)) (fits_literal _ _))]
  exact product_coefficients n ps l w (basis n d)

theorem image_polynomial {n d : Nat} {ps : List Poly} {l : Literal}
    (h : ∀ p∈ps,degreeOK n d p=true) :
    (consequences n d ps l).map (coefficients (basis n d))=
      image (highBasis n d).length (basis n d).length (highMatrix n d ps l) (lowMatrix n d ps l) := by
  unfold consequences image legalMasks
  rw [List.map_map]
  apply List.map_congr_left
  intro w _
  exact product_low h w

theorem low_equiv {n d : Nat} {p q : Poly} (hp : degreeOK n d p=true)
    (hq : degreeOK n d q=true)
    (e : coefficients (basis n d) p=coefficients (basis n d) q) :
    Equivalent n p q := by
  intro a al
  have cover {r : Poly} (h : degreeOK n d r=true) : ∀ t∈r,t.1∈basis n d := by
    intro t ht
    exact (mem_basis n d t.1).mpr ⟨degreeOK_fits h t ht,(degreeOK_iff.mp h).2 t ht⟩
  have pEq := coeffs_linear (basis n d) p (fun s => contained s a)
    (basis_nodup n d) (cover hp)
  have qEq := coeffs_linear (basis n d) q (fun s => contained s a)
    (basis_nodup n d) (cover hq)
  rw [linear_eval,e,qEq,linear_eval] at pEq
  exact pEq.symm

/-- Every legal product of an arbitrary combination of input rows
is represented by a combination of the computed consequences. -/
theorem operator_complete {n d : Nat} {ps : List Poly} {l : Literal}
    (h : ∀ p∈ps,degreeOK n d p=true) (w : Bits) (wl : w.length=ps.length)
    (legal : degreeOK n d (product n (combo w ps) l)=true) :
    ∃ a : Bits,a.length=(consequences n d ps l).length ∧
      Equivalent n (combo a (consequences n d ps l)) (product n (combo w ps) l) := by
  have z := (legal_iff h w).mpr legal
  have len : w.length=(highMatrix n d ps l).length := wl.trans (dimensions n d ps l).1.symm
  obtain ⟨a,al,e⟩ := image_complete (high_width n d ps l) (low_width n d ps l) w len z
  have li := congrArg List.length (image_polynomial (l := l) h)
  simp only [List.length_map] at li
  refine ⟨a,al.trans li.symm,?_⟩
  apply low_equiv (combo_degree (consequence_cap h) a) legal
  rw [combo_coefficients,image_polynomial h,e,product_low h]

/-- Conversely, every combination of generated rows has a legal
preimage combination, not merely a sound pointwise consequence. -/
theorem operator_sound {n d : Nat} {ps : List Poly} {l : Literal}
    (h : ∀ p∈ps,degreeOK n d p=true) (a : Bits) :
    ∃ w : Bits,w.length=ps.length ∧ degreeOK n d (product n (combo w ps) l)=true ∧
      Equivalent n (combo a (consequences n d ps l)) (product n (combo w ps) l) := by
  obtain ⟨w,wl,z,e⟩ := image_sound (high_width n d ps l) (low_width n d ps l) a
  have cap := (legal_iff h w).mp z
  refine ⟨w,wl.trans (dimensions n d ps l).1,cap,?_⟩
  apply low_equiv (combo_degree (consequence_cap h) a) cap
  rw [combo_coefficients,image_polynomial h,e,product_low h]

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
