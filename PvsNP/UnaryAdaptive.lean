import PvsNP.UnaryRange

/-! Choose the next variable by a proved upper bound on the
number of rank terms instead of by the truth-table boundary width.
The bound can be loose; correctness is independent of the choice. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight
open BooleanPolynomial (Congruent congr_mul Bounded cubeCount cubeCount_sat cubeCount_nonneg total_indicator_bound)
open BooleanPolynomial.ModulusCover (smallModulus small_moduli_detect)

def branchBudget (p : Int) (x : Nat) (b : Bool) (fs : List Factor) : Nat :=
  (fs.map fun t => (condition p x b t).length).prod

def budget (p : Int) (x : Nat) (fs : List Factor) : Nat :=
  branchBudget p x false (bucket x fs)+branchBudget p x true (bucket x fs)

theorem budget_bound (p : Int) (x : Nat) (fs : List Factor) :
    (project p x (bucket x fs)).length≤budget p x fs := by
  exact Nat.le_trans (add_length p _ _)
    (Nat.add_le_add (branch_length p x false _) (branch_length p x true _))

def best (p : Int) (fs : List Factor) (x : Nat) : List Nat → Nat
  | [] => x
  | y::ys =>
    let z := best p fs y ys
    if budget p x fs≤budget p z fs then x else z

theorem best_mem (p : Int) (fs : List Factor) (x : Nat) (xs : List Nat) :
    best p fs x xs∈x::xs := by
  induction xs generalizing x with
  | nil => simp [best]
  | cons y ys ih =>
    simp only [best]
    split
    · simp
    · exact List.mem_cons_of_mem _ (ih y)

theorem best_min (p : Int) (fs : List Factor) (x : Nat) (xs : List Nat) {y : Nat}
    (hy : y∈x::xs) : budget p (best p fs x xs) fs≤budget p y fs := by
  induction xs generalizing x with
  | nil =>
    simp at hy
    subst y
    simp [best]
  | cons z zs ih =>
    simp only [best]
    split
    next le =>
      rcases List.mem_cons.mp hy with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_trans le (ih z hm)
    next gt =>
      rcases List.mem_cons.mp hy with rfl | hm
      · omega
      · exact ih z hm

def zeroFactor : Factor → Bool
  | .clause c => c.isEmpty
  | .sum s => s.isEmpty

theorem zero_factor_value {t : Factor} (h : zeroFactor t=true) (a : Assignment) :
    t.value a=0 := by
  cases t with
  | clause c =>
    have e : c=[] := List.isEmpty_iff.mp h
    subst c
    rfl
  | sum s =>
    have e : s=[] := List.isEmpty_iff.mp h
    subst s
    rfl

def hasZero (fs : List Factor) : Bool := fs.any zeroFactor

theorem zero_product {fs : List Factor} (h : hasZero fs=true) (a : Assignment) :
    factorProduct fs a=0 := by
  induction fs with
  | nil => contradiction
  | cons t ts ih =>
    have e : zeroFactor t=true ∨ hasZero ts=true := by simpa [hasZero] using h
    change t.value a*factorProduct ts a=0
    rcases e with z | z
    · rw [zero_factor_value z,Int.zero_mul]
    · rw [ih z,Int.mul_zero]

def adaptive (p : Int) : Nat → List Nat → List Factor → Int
  | 0,_,fs => factorModProduct p fs (fun _ => false)
  | fuel+1,xs,fs =>
    if hasZero fs then 0 else
      match xs with
      | [] => factorModProduct p fs (fun _ => false)
      | x::tail =>
        let b := best p fs x tail
        adaptive p fuel (xs.erase b) (step p b fs)

theorem adaptive_exact (p : Int) (fuel : Nat) (xs : List Nat) (fs : List Factor)
    (h : xs.length≤fuel) :
    adaptive p fuel xs fs=ResidueTable.sumVars xs (factorProduct fs) (fun _ => false)%p := by
  induction fuel generalizing xs fs with
  | zero =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact factor_mod_product_exact p fs _
  | succ fuel ih =>
    simp only [adaptive]
    split
    next yes =>
      rw [ResidueTable.sum_vars_pointwise _ (zero_product yes),ResidueTable.sum_vars_zero,Int.zero_emod]
    next no =>
      cases xs with
      | nil => exact factor_mod_product_exact p fs _
      | cons x tail =>
        let b := best p fs x tail
        have bm : b∈x::tail := best_mem p fs x tail
        have bl : ((x::tail).erase b).length≤fuel := by
          rw [List.length_erase_of_mem bm]
          simp at h ⊢
          omega
        change adaptive p fuel ((x::tail).erase b) (step p b fs)=_
        rw [ih _ _ bl,ResidueTable.sum_vars_perm (List.perm_cons_erase bm) (factorProduct fs) (fun _ => false)]
        exact ResidueTable.sum_vars_congr _ (step_exact p b fs) _

def adaptiveCount (p : Int) (n : Nat) (f : Formula) : Int :=
  adaptive p n (List.range n) (compile f)

theorem adaptive_count_exact {n : Nat} {f : Formula} (h : Bounded n f) (p : Int) :
    adaptiveCount p n f=cubeCount n f%p := by
  rw [adaptiveCount,adaptive_exact p n _ _ (by simp),
    ResidueTable.sum_vars_pointwise _ (compile_product f),ResidueTable.sum_compile_count h]

def adaptiveSAT (n : Nat) (f : Formula) : Bool :=
  (List.range (n+1)).any (fun i => adaptiveCount (smallModulus n i) n f != 0)

theorem adaptive_sat_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    adaptiveSAT n f=true ↔ Satisfiable f := by
  unfold adaptiveSAT
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,adaptive_count_exact h]
  constructor <;> rintro ⟨i,hi,ne⟩ <;> exact ⟨i,by omega,ne⟩

theorem adaptive_sat_all (f : Formula) :
    adaptiveSAT (formulaCode f).length f=true ↔ Satisfiable f :=
  adaptive_sat_correct (fun _ hc _ hl => lit_lt_formula hc hl)

end PvsNP.CNF.UnaryWeight
