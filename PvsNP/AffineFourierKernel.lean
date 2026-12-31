import PvsNP.AffineFourierPrune

/-! A suffix kernel is computed by Gaussian elimination on homogeneous
rows. Entailment in that kernel is an executable conservative support
filter; no explicit set of all XOR combinations is constructed. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient)

def homogeneous (f : FormCNF) : System :=
  f.flatMap fun c => c.map fun l => (l.1.1,false)

theorem homogeneous_bounded {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    Bounded n (homogeneous f) := by
  intro r hr
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
  exact hf c hc l hl

theorem homogeneous_model {f : FormCNF} {a : Bits} (h : Model (homogeneous f) a) :
    ∀ c∈f,∀ l∈c,dot l.1.1 a=false := by
  intro c hc l hl
  exact h (l.1.1,false) (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)

def suffixKernel (n : Nat) (f : FormCNF) : Option Space := normalizeSpace n (homogeneous f)

def keep (k : Option Space) (s : Bits) : Bool :=
  match k with
  | none => true
  | some p => impliedRow p (s,false)

theorem suffix_support {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    Supported (fun s => keep (suffixKernel n f) s=true) (formulaProduct n f) := by
  intro t ht
  cases e : suffixKernel n f with
  | none => rfl
  | some p =>
    have ⟨hp,eq,_⟩ := normalize_space_valid (homogeneous_bounded hf) e
    change impliedRow p (t.1,false)=true
    apply (implied_row_iff hp).mpr
    intro a len model
    have h := homogeneous_model ((eq a len).mp model)
    exact formula_product_support h t ht

theorem suffix_prune_exact {n : Nat} {f : FormCNF} {p : Poly}
    (hf : FormBounded n f) (hp : BooleanPolynomial.Fits n p) :
    coefficient (List.replicate n false) (mul (prune (keep (suffixKernel n f)) p) (formulaProduct n f))=
      coefficient (List.replicate n false) (mul p (formulaProduct n f)) :=
  zero_prune hp (formula_product_fits hf) (suffix_support hf)

end PvsNP.CNF.Affine.Fourier
