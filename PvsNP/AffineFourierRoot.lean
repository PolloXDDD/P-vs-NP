import PvsNP.AffineFourierMeasured

/-! The root only needs the zero frequency. Pair equal child masks
directly instead of materializing an otherwise unnecessary Cartesian
product and then discarding every nonzero frequency. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient)

theorem coefficient_prune_kept {p : Poly} {s : Bits} {b : Bits → Bool}
    (h : b s=true) : coefficient s (prune b p)=coefficient s p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    unfold prune at ih ⊢
    rw [List.filter_cons]
    by_cases e : t.1=s
    · simp [e,h,coefficient,ih]
    · cases hb : b t.1
      · simp [coefficient,e,ih]
      · simp [coefficient,e,ih]

theorem zero_kept (n : Nat) : keep (suffixKernel n []) (List.replicate n false)=true := by
  have h := keep_compatible (n:=n) (f:=[]) (by intro c hc; contradiction)
    (compatible_constant n [] 1)
  exact h (List.replicate n false,1) (by simp [BooleanPolynomial.constant])

def pairedRootZero (n : Nat) : ClauseTree → Int
  | .node l r =>
    pairing (l.contract n r.flatten) (r.contract n l.flatten)
  | t => treeZero n t

theorem paired_root_exact {n : Nat} {t : ClauseTree} (ht : FormBounded n t.flatten) :
    pairedRootZero n t=treeZero n t := by
  cases t with
  | empty => rfl
  | leaf c => rfl
  | node l r =>
    have hl := bounded_left ht
    have hr := bounded_right ht
    change pairing (l.contract n r.flatten) (r.contract n l.flatten)=
      coefficient (List.replicate n false)
        (prune (keep (suffixKernel n [])) (mul (l.contract n r.flatten) (r.contract n l.flatten)))
    rw [coefficient_prune_kept (zero_kept n),
      zero_product (contract_fits hl r.flatten) (contract_fits hr l.flatten)]

def pairedRootCount (n : Nat) (t : ClauseTree) : Int :=
  ((2:Int)^n*pairedRootZero n t)/((2:Int)^degree t.flatten)

theorem paired_root_count {n : Nat} {t : ClauseTree} (ht : FormBounded n t.flatten) :
    pairedRootCount n t=Int.ofNat (countForms n [] t.flatten) := by
  unfold pairedRootCount
  rw [paired_root_exact ht]
  exact tree_count_exact ht

end PvsNP.CNF.Affine.Fourier
