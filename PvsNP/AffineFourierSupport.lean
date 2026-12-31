import PvsNP.AffineTripleCost

/-! Frequency support is closed under XOR. In particular, every
stored mask annihilates the common kernel of the input rows. This
will allow filtering against future row spans without enumerating
their exponentially many linear combinations. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Term Poly normalize constant sub neg)

def Supported (Q : Bits → Prop) (p : Poly) : Prop := ∀ t∈p,Q t.1

theorem support_normalize {Q : Bits → Prop} {p : Poly} (h : Supported Q p) :
    Supported Q (normalize p) := by
  intro t ht
  obtain ⟨u,hu,e⟩ := BooleanPolynomial.merge_key (List.mem_filter.mp ht).1
  rw [e]
  exact h u hu

theorem support_mul {Q : Bits → Prop} {p q : Poly}
    (closure : ∀ s t : Bits,Q s → Q t → Q (addBits s t))
    (hp : Supported Q p) (hq : Supported Q q) : Supported Q (mul p q) := by
  apply support_normalize
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  exact closure u.1 v.1 (hp u hu) (hq v hv)

theorem support_constant {Q : Bits → Prop} {n : Nat} (hz : Q (List.replicate n false)) (c : Int) :
    Supported Q (constant n c) := by
  intro t ht
  simp [constant] at ht
  subst t
  exact hz

theorem support_sub {Q : Bits → Prop} {p q : Poly}
    (hp : Supported Q p) (hq : Supported Q q) : Supported Q (sub p q) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hp t ht
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact hq u hu

theorem row_support {n : Nat} {r : Row} {a : Bits} (h : dot r.1 a=false) :
    Supported (fun s => dot s a=false) (rowNumerator n r) := by
  apply support_normalize
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact zero_replicate_dot _ _
  · simp [pad,dot_append_zeros,h]

theorem xor_kernel (a s t : Bits) (hs : dot s a=false) (ht : dot t a=false) :
    dot (addBits s t) a=false := by simp [dot_add,hs,ht]

theorem row_product_support {n : Nat} {rs : System} {a : Bits}
    (h : ∀ r∈rs,dot r.1 a=false) :
    Supported (fun s => dot s a=false) (rowProduct n rs) := by
  induction rs with
  | nil => exact support_constant (zero_replicate_dot n a) _
  | cons r rs ih =>
    exact support_mul (xor_kernel a) (row_support (h r (by simp)))
      (ih (fun t ht => h t (by simp [ht])))

theorem formula_product_support {n : Nat} {f : FormCNF} {a : Bits}
    (h : ∀ c∈f,∀ l∈c,dot l.1.1 a=false) :
    Supported (fun s => dot s a=false) (formulaProduct n f) := by
  induction f with
  | nil => exact support_constant (zero_replicate_dot n a) _
  | cons c f ih =>
    apply support_mul (xor_kernel a)
    · unfold clauseNumerator
      apply support_normalize
      apply support_sub (support_constant (Q:=fun s => dot s a=false) (zero_replicate_dot n a) _)
      apply row_product_support
      intro r hr
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
      exact h c (by simp) l hl
    · exact ih (fun d hd l hl => h d (by simp [hd]) l hl)

theorem numerator_support {n : Nat} {rs : System} {f : FormCNF} {a : Bits}
    (hr : ∀ r∈rs,dot r.1 a=false)
    (hf : ∀ c∈f,∀ l∈c,dot l.1.1 a=false) :
    Supported (fun s => dot s a=false) (numerator n rs f) :=
  support_mul (xor_kernel a) (row_product_support hr) (formula_product_support hf)

theorem numerator_length {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    (numerator n rs f).length≤2^n := by
  let p := numerator n rs f
  have unique : BooleanPolynomial.Unique p := BooleanPolynomial.normalize_unique _
  have nd : (p.map Prod.fst).Nodup := List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr unique)
  have le := nd.length_le_of_subset (l₂:=ParityProjection.words n) (by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    rw [←numerator_fits hr hf t ht]
    exact InterfaceTable.mem_words t.1)
  simpa [p,ParityProjection.words_length] using le

end PvsNP.CNF.Affine.Fourier
