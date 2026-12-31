import PvsNP.AffineFourierStream

/-! Contextual contraction on arbitrary binary clause trees. A
subtree's retained polynomial is interchangeable with its full
product in every compatible exterior spectral context. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient constant Unique)

inductive ClauseTree where
  | empty
  | leaf (c : List FormLiteral)
  | node (left right : ClauseTree)
  deriving Repr

def ClauseTree.flatten : ClauseTree → FormCNF
  | .empty => []
  | .leaf c => [c]
  | .node l r => l.flatten++r.flatten

def ClauseTree.full (n : Nat) : ClauseTree → Poly
  | .empty => constant n 1
  | .leaf c => clauseNumerator n c
  | .node l r => mul (l.full n) (r.full n)

def ClauseTree.contract (n : Nat) (outside : FormCNF) : ClauseTree → Poly
  | .empty => prune (keep (suffixKernel n outside)) (constant n 1)
  | .leaf c => prune (keep (suffixKernel n outside)) (clauseNumerator n c)
  | .node l r => prune (keep (suffixKernel n outside))
      (mul (l.contract n (outside++r.flatten)) (r.contract n (outside++l.flatten)))

def Compatible (n : Nat) (f : FormCNF) (p : Poly) : Prop :=
  ∀ a : Bits,a.length=n → Model (homogeneous f) a → Supported (fun s => dot s a=false) p

theorem homogeneous_append (f g : FormCNF) :
    homogeneous (f++g)=homogeneous f++homogeneous g := by simp [homogeneous,List.flatMap_append]

theorem homogeneous_left {f g : FormCNF} {a : Bits}
    (h : Model (homogeneous (f++g)) a) : Model (homogeneous f) a := by
  rw [homogeneous_append] at h
  exact fun r hr => h r (List.mem_append_left _ hr)

theorem homogeneous_right {f g : FormCNF} {a : Bits}
    (h : Model (homogeneous (f++g)) a) : Model (homogeneous g) a := by
  rw [homogeneous_append] at h
  exact fun r hr => h r (List.mem_append_right _ hr)

theorem bounded_left {n : Nat} {f g : FormCNF} (h : FormBounded n (f++g)) :
    FormBounded n f := fun c hc => h c (List.mem_append_left _ hc)

theorem bounded_right {n : Nat} {f g : FormCNF} (h : FormBounded n (f++g)) :
    FormBounded n g := fun c hc => h c (List.mem_append_right _ hc)

theorem bounded_cat {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) : FormBounded n (f++g) :=
  fun c hc => (List.mem_append.mp hc).elim (hf c) (hg c)

theorem compatible_mul {n : Nat} {f g : FormCNF} {p q : Poly}
    (hp : Compatible n f p) (hq : Compatible n g q) : Compatible n (f++g) (mul p q) := by
  intro a len h
  exact support_mul (xor_kernel a) (hp a len (homogeneous_left h))
    (hq a len (homogeneous_right h))

theorem compatible_mul_rev {n : Nat} {f g : FormCNF} {p q : Poly}
    (hp : Compatible n f p) (hq : Compatible n g q) : Compatible n (g++f) (mul p q) := by
  intro a len h
  exact support_mul (xor_kernel a) (hp a len (homogeneous_right h))
    (hq a len (homogeneous_left h))

theorem compatible_prune {n : Nat} {f : FormCNF} {p : Poly} {b : Bits → Bool}
    (h : Compatible n f p) : Compatible n f (prune b p) :=
  fun a len m => support_prune (h a len m)

theorem compatible_constant (n : Nat) (f : FormCNF) (c : Int) :
    Compatible n f (constant n c) := by
  intro a len _
  exact support_constant (zero_replicate_dot n a) c

theorem compatible_clause (n : Nat) (c : List FormLiteral) :
    Compatible n [c] (clauseNumerator n c) := by
  intro a len m
  exact clause_annihilates (homogeneous_model m c (by simp))

theorem keep_compatible {n : Nat} {f : FormCNF} {p : Poly}
    (hf : FormBounded n f) (hp : Compatible n f p) :
    Supported (fun s => keep (suffixKernel n f) s=true) p := by
  obtain ⟨k,e,hk,eq⟩ := suffix_exists hf
  intro t ht
  rw [e]
  apply (implied_row_iff hk).mpr
  intro a len m
  exact hp a len ((eq a len).mp m) t ht

theorem kept_compatible {n : Nat} {f : FormCNF} {p : Poly}
    (hf : FormBounded n f)
    (hp : Supported (fun s => keep (suffixKernel n f) s=true) p) :
    Compatible n f p := by
  obtain ⟨k,e,hk,eq⟩ := suffix_exists hf
  intro a len m t ht
  have h := hp t ht
  rw [e] at h
  exact (implied_row_iff hk).mp h a len ((eq a len).mpr m)

theorem full_fits {n : Nat} {t : ClauseTree} (h : FormBounded n t.flatten) :
    BooleanPolynomial.Fits n (t.full n) := by
  induction t with
  | empty => exact BooleanPolynomial.fits_constant _ _
  | leaf c => exact clause_numerator_fits (h c (by simp [ClauseTree.flatten]))
  | node l r il ir => exact fits_mul (il (bounded_left h)) (ir (bounded_right h))

theorem full_compatible (n : Nat) (t : ClauseTree) : Compatible n t.flatten (t.full n) := by
  induction t with
  | empty => exact compatible_constant _ _ _
  | leaf c => exact compatible_clause _ _
  | node l r il ir => exact compatible_mul il ir

theorem contract_fits {n : Nat} {t : ClauseTree} (h : FormBounded n t.flatten) (outside : FormCNF) :
    BooleanPolynomial.Fits n (t.contract n outside) := by
  induction t generalizing outside with
  | empty => exact prune_fits (BooleanPolynomial.fits_constant _ _)
  | leaf c => exact prune_fits (clause_numerator_fits (h c (by simp [ClauseTree.flatten])))
  | node l r il ir => exact prune_fits (fits_mul (il (bounded_left h) _) (ir (bounded_right h) _))

theorem contract_compatible (n : Nat) (t : ClauseTree) (outside : FormCNF) :
    Compatible n t.flatten (t.contract n outside) := by
  induction t generalizing outside with
  | empty => exact compatible_prune (compatible_constant _ _ _)
  | leaf c => exact compatible_prune (compatible_clause _ _)
  | node l r il ir => exact compatible_prune (compatible_mul (il _) (ir _))

theorem contract_kept (n : Nat) (t : ClauseTree) (outside : FormCNF) :
    Supported (fun s => keep (suffixKernel n outside) s=true) (t.contract n outside) := by
  cases t <;> exact prune_kept _ _

theorem contract_unique (n : Nat) (t : ClauseTree) (outside : FormCNF) :
    Unique (t.contract n outside) := by
  cases t with
  | empty => exact unique_prune (List.Pairwise.cons (by simp) List.Pairwise.nil)
  | leaf c => exact unique_prune (BooleanPolynomial.normalize_unique _)
  | node l r => exact unique_prune (unique_mul _ _)

def zeroPair (n : Nat) (p q : Poly) : Int :=
  coefficient (List.replicate n false) (mul p q)

theorem zero_assoc {n : Nat} {p q r : Poly}
    (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q) (hr : BooleanPolynomial.Fits n r) :
    zeroPair n (mul p q) r=zeroPair n p (mul q r) := by
  unfold zeroPair
  apply coefficient_ext (by simp) (fits_mul (fits_mul hp hq) hr) (fits_mul hp (fits_mul hq hr))
  intro a _
  simp only [eval_mul,Int.mul_assoc]

theorem zero_exchange {n : Nat} {p q r : Poly}
    (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q) (hr : BooleanPolynomial.Fits n r) :
    zeroPair n (mul p q) r=zeroPair n q (mul p r) := by
  unfold zeroPair
  apply coefficient_ext (by simp) (fits_mul (fits_mul hp hq) hr) (fits_mul hq (fits_mul hp hr))
  intro a _
  simp only [eval_mul]
  ac_rfl

theorem contextual_exact {n : Nat} {t : ClauseTree} {outside : FormCNF} {q : Poly}
    (ht : FormBounded n t.flatten) (ho : FormBounded n outside)
    (hq : BooleanPolynomial.Fits n q) (hc : Compatible n outside q) :
    zeroPair n (t.contract n outside) q=zeroPair n (t.full n) q := by
  induction t generalizing outside q with
  | empty =>
    exact zero_prune (BooleanPolynomial.fits_constant _ _) hq (keep_compatible ho hc)
  | leaf c =>
    exact zero_prune (clause_numerator_fits (ht c (by simp [ClauseTree.flatten]))) hq (keep_compatible ho hc)
  | node l r il ir =>
    have hl := bounded_left ht
    have hr := bounded_right ht
    let a := l.contract n (outside++r.flatten)
    let b := r.contract n (outside++l.flatten)
    have af := contract_fits hl (outside++r.flatten)
    have bf := contract_fits hr (outside++l.flatten)
    have lf := full_fits hl
    have rf := full_fits hr
    have bs : Compatible n (outside++r.flatten) (mul b q) :=
      compatible_mul_rev (contract_compatible n r _) hc
    have ls : Compatible n (outside++l.flatten) (mul (l.full n) q) :=
      compatible_mul_rev (full_compatible n l) hc
    change zeroPair n (prune (keep (suffixKernel n outside)) (mul a b)) q=
      zeroPair n (mul (l.full n) (r.full n)) q
    calc
      _ = zeroPair n (mul a b) q := zero_prune (fits_mul af bf) hq (keep_compatible ho hc)
      _ = zeroPair n a (mul b q) := zero_assoc af bf hq
      _ = zeroPair n (l.full n) (mul b q) := il hl (bounded_cat ho hr) (fits_mul bf hq) bs
      _ = zeroPair n (mul (l.full n) b) q := (zero_assoc lf bf hq).symm
      _ = zeroPair n b (mul (l.full n) q) := zero_exchange lf bf hq
      _ = zeroPair n (r.full n) (mul (l.full n) q) := ir hr (bounded_cat ho hl) (fits_mul lf hq) ls
      _ = _ := (zero_exchange lf rf hq).symm

end PvsNP.CNF.Affine.Fourier
