import PvsNP.BooleanDegreeDecision
import PvsNP.BooleanRefutationLower

/-! Explicit limits of the certificate format and structural bounds.
These are not unrestricted lower bounds on SAT or on polynomial
calculus with different inference rules. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Degree
open Refutation (wideConflict negativeUnits)

theorem wide_scope (n : Nat) : (InterfaceTable.clauseScope (wideClause n)).length=n := by
  have eq : (wideClause n).map Literal.index=List.range n := by
    simp [wideClause,List.map_map,Function.comp_def]
  rw [InterfaceTable.clauseScope,eq,ResolutionWidth.ParityCert.erase_nodup List.nodup_range]
  simp

theorem wide_skipped {n d : Nat} (h : d<n) :
    system n d (wideConflict n)=system n d (negativeUnits n) := by
  have ne : ¬ (InterfaceTable.clauseScope (wideClause n)).length≤d := by
    rw [wide_scope]
    omega
  simp [system,products,wideConflict,clauseProducts,ne]

theorem wide_low_degree_none {n d : Nat} (h : d<n) :
    generate n d (wideConflict n)=none := by
  have b : Bounded n (negativeUnits n) := Refutation.units_bounded n
  let a := List.replicate n false
  have al : a.length=n := by simp [a]
  have yes : formulaSat a (negativeUnits n)=true := by
    rw [←al,Refutation.units_sat]
    simp [a]
  have m := model_lift (d:=d) al b yes
  cases e : generate n d (wideConflict n) with
  | none => rfl
  | some mask =>
    have cert := (Bool.and_eq_true_iff.mp (generated_verified e)).2
    rw [wide_skipped h] at cert
    exact False.elim (Affine.Dual.verify_sound (system_bounded n d _) cert _ m)

theorem wide_first_full (n : Nat) :
    ∃ mask,firstRefutation n (wideConflict n) n=some (n,mask) := by
  obtain ⟨⟨d,w⟩,e⟩ := (adaptive_iff (Refutation.conflict_bounded n)).mpr (Refutation.conflict_unsat n)
  obtain ⟨le,g,_⟩ := first_spec e
  have eq : d=n := by
    apply Nat.le_antisymm le
    apply Nat.le_of_not_gt
    intro lt
    rw [wide_low_degree_none lt] at g
    contradiction
  subst d
  exact ⟨w,e⟩

/-- The complete hierarchy really contains all 2^n square-free
monomials, not a polynomial-size symbolic description of them. -/
theorem full_basis_count (n : Nat) : (basis n n).length=2^n := by
  have l : (basis n n).length≤(ParityProjection.words n).length := by
    apply List.Nodup.length_le_of_subset (basis_nodup n n)
    intro s hs
    have len := (mem_basis n n s).mp hs
    simpa [len.1] using InterfaceTable.mem_words s
  have r : (ParityProjection.words n).length≤(basis n n).length := by
    apply List.Nodup.length_le_of_subset (ParityProjection.words_nodup n)
    intro s hs
    exact full_basis n s (ParityProjection.word_length hs)
  rw [ParityProjection.words_length] at l r
  omega

theorem mask_bound {n d : Nat} {f : Formula} {mask : Bits}
    (h : generate n d f=some mask) : mask.length≤1+f.length*(n+1)^d := by
  have ok := (Bool.and_eq_true_iff.mp (generated_verified h)).2
  have cert := Affine.Dual.verified_certificate (system_bounded n d f) ok
  rw [cert.1]
  exact system_rows n d f

theorem row_additions_bound (n d : Nat) (f : Formula) :
    Affine.Dual.additions (basis n d).length (Affine.Dual.init (system n d f))≤
      (n+1)^d*(1+f.length*(n+1)^d) := by
  apply Nat.le_trans (Affine.Dual.additions_bound _ _)
  rw [Affine.Dual.init_length]
  exact Nat.mul_le_mul (basis_count n d) (system_rows n d f)

end PvsNP.CNF.BooleanPolynomial.Degree
