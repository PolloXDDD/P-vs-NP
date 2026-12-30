import PvsNP.ResidueWidth

/-! A constant zero factor makes the entire modular sum zero.
It is safe to terminate that modulus query immediately; a zero
residue alone is not an UNSAT certificate for the original CNF. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable
open BooleanPolynomial (Congruent congr_mul Bounded cubeCount cubeCount_sat cubeCount_nonneg total_indicator_bound)
open BooleanPolynomial.ModulusCover (smallModulus small_moduli_detect)

def constantZero (p : Int) (t : Factor) : Bool :=
  t.scope.isEmpty && t.value (fun _ => false)%p==0

def hasZero (p : Int) (fs : List Factor) : Bool := fs.any (constantZero p)

theorem constant_zero_value {p : Int} {t : Factor} (h : constantZero p t=true) (a : Assignment) :
    t.value a%p=0 := by
  obtain ⟨hs,hv⟩ := Bool.and_eq_true_iff.mp h
  have eq : t.scope=[] := List.isEmpty_iff.mp hs
  have ag : InterfaceTable.AgreeOn t.scope a (fun _ => false) := by simp [InterfaceTable.AgreeOn,eq]
  rw [factor_congr ag]
  simpa using hv

theorem product_zero_of_mem {p : Int} {fs : List Factor} {t : Factor}
    (ht : t∈fs) (h : t.value (fun _ => false)%p=0)
    (const : ∀ a,t.value a=t.value (fun _ => false)) (a : Assignment) :
    product fs a%p=0 := by
  induction fs with
  | nil => contradiction
  | cons u us ih =>
    change (u.value a*product us a)%p=0
    rcases List.mem_cons.mp ht with rfl | hm
    · rw [Int.mul_emod,const a,h,Int.zero_mul,Int.zero_emod]
    · rw [Int.mul_emod,ih hm,Int.mul_zero,Int.zero_emod]

theorem has_zero_product {p : Int} {fs : List Factor} (h : hasZero p fs=true)
    (a : Assignment) : Congruent p (product fs a) 0 := by
  obtain ⟨t,ht,hz⟩ := List.any_eq_true.mp h
  have hs : t.scope=[] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hz).1
  have cn : ∀ b,t.value b=t.value (fun _ => false) := by
    intro b
    apply factor_congr
    simp [InterfaceTable.AgreeOn,hs]
  unfold Congruent
  rw [Int.zero_emod]
  exact product_zero_of_mem ht (constant_zero_value hz _) cn a

theorem sum_vars_zero (xs : List Nat) (a : Assignment) :
    sumVars xs (fun _ => 0) a=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [sumVars] using ih

def adaptiveEarly (p : Int) : Nat → List Nat → List Factor → Int
  | 0,_,fs => modProduct p fs (fun _ => false)
  | fuel+1,xs,fs =>
    if hasZero p fs then 0 else
      match xs with
      | [] => modProduct p fs (fun _ => false)
      | x::tail =>
        let b := bestVar fs x tail
        adaptiveEarly p fuel (xs.erase b) (stepSplit p b fs)

theorem adaptive_early_exact (p : Int) (fuel : Nat) (xs : List Nat) (fs : List Factor)
    (h : xs.length≤fuel) :
    adaptiveEarly p fuel xs fs=sumVars xs (product fs) (fun _ => false)%p := by
  induction fuel generalizing xs fs with
  | zero =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact mod_product_exact p fs _
  | succ fuel ih =>
    simp only [adaptiveEarly]
    split
    next yes =>
      have e := sum_vars_congr xs (has_zero_product yes) (fun _ => false)
      unfold Congruent at e
      rw [e,sum_vars_zero,Int.zero_emod]
    next no =>
      cases xs with
      | nil => exact mod_product_exact p fs _
      | cons x tail =>
        let b := bestVar fs x tail
        have bm : b∈x::tail := best_var_mem fs x tail
        have bl : ((x::tail).erase b).length≤fuel := by
          rw [List.length_erase_of_mem bm]
          simp at h ⊢
          omega
        change adaptiveEarly p fuel ((x::tail).erase b) (stepSplit p b fs)=_
        rw [ih _ _ bl,sum_vars_perm (List.perm_cons_erase bm) (product fs) (fun _ => false)]
        exact sum_vars_congr _ (step_split_exact p b fs) _

def earlyCount (p : Int) (n : Nat) (f : Formula) : Int :=
  adaptiveEarly p n (List.range n) (compile f)

theorem early_count_exact {n : Nat} {f : Formula} (h : Bounded n f) (p : Int) :
    earlyCount p n f=cubeCount n f%p := by
  rw [earlyCount,adaptive_early_exact p n _ _ (by simp),sum_compile_count h]

def earlySAT (n : Nat) (f : Formula) : Bool :=
  (List.range (n+1)).any (fun i => earlyCount (smallModulus n i) n f != 0)

theorem early_sat_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    earlySAT n f=true ↔ Satisfiable f := by
  unfold earlySAT
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,early_count_exact h]
  constructor <;> rintro ⟨i,hi,ne⟩ <;> exact ⟨i,by omega,ne⟩

theorem early_sat_all (f : Formula) :
    earlySAT (formulaCode f).length f=true ↔ Satisfiable f :=
  early_sat_correct (fun _ hc _ hl => lit_lt_formula hc hl)

end PvsNP.CNF.ResidueTable
