import PvsNP.ResidueScalarBounds

/-! Elimination order is semantically irrelevant, so the solver
can choose variables using the current compressed scopes.
The greedy heuristic minimizes the immediate boundary, not
the global width. Its correctness does not assume heuristic success. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable
open VariableElimination (override)
open BooleanPolynomial (Congruent Bounded cubeCount cubeCount_sat cubeCount_nonneg total_indicator_bound)
open BooleanPolynomial.ModulusCover (smallModulus small_moduli_detect)

theorem sum_vars_pointwise (xs : List Nat) {f g : Assignment → Int}
    (h : ∀ a,f a=g a) (a : Assignment) :
    sumVars xs f a=sumVars xs g a := by
  induction xs generalizing f g with
  | nil => exact h a
  | cons x xs ih =>
    exact ih (fun b => by rw [h (override b x false),h (override b x true)])

theorem override_commute {x y : Nat} (h : x≠y) (a : Assignment) (u v : Bool) :
    override (override a x u) y v=override (override a y v) x u := by
  funext i
  by_cases hx : i=x
  · subst i
    simp [override,h]
  · by_cases hy : i=y
    · subst i
      simp [override,hx]
    · simp [override,hx,hy]

theorem sum_vars_swap (x y : Nat) (xs : List Nat) (f : Assignment → Int) (a : Assignment) :
    sumVars (y::x::xs) f a=sumVars (x::y::xs) f a := by
  by_cases eq : x=y
  · subst y; rfl
  · simp only [sumVars]
    apply sum_vars_pointwise
    intro b
    rw [override_commute eq b false false,override_commute eq b false true,
      override_commute eq b true false,override_commute eq b true true]
    ac_rfl

theorem sum_vars_perm {xs ys : List Nat} (h : xs.Perm ys) (f : Assignment → Int) (a : Assignment) :
    sumVars xs f a=sumVars ys f a := by
  induction h generalizing f with
  | nil => rfl
  | cons x h ih => exact ih _
  | swap x y zs => exact sum_vars_swap x y zs f a
  | trans h k ih ih' => exact (ih _).trans (ih' _)

def width (x : Nat) (fs : List Factor) : Nat := (boundary x (bucket x fs)).length

def bestVar (fs : List Factor) (x : Nat) : List Nat → Nat
  | [] => x
  | y::ys =>
    let b := bestVar fs y ys
    if width x fs≤width b fs then x else b

theorem best_var_mem (fs : List Factor) (x : Nat) (xs : List Nat) :
    bestVar fs x xs∈x::xs := by
  induction xs generalizing x with
  | nil => simp [bestVar]
  | cons y ys ih =>
    simp only [bestVar]
    split
    · simp
    · exact List.mem_cons_of_mem _ (ih y)

theorem best_var_min (fs : List Factor) (x : Nat) (xs : List Nat) {y : Nat} (hy : y∈x::xs) :
    width (bestVar fs x xs) fs≤width y fs := by
  induction xs generalizing x with
  | nil =>
    simp at hy
    subst y
    simp [bestVar]
  | cons z zs ih =>
    simp only [bestVar]
    split
    next le =>
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans le (ih z hy)
    next gt =>
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact ih z hy

def adaptive : Nat → Int → List Nat → List Factor → List Factor
  | 0,_,_,fs => fs
  | _+1,_,[],fs => fs
  | fuel+1,p,x::xs,fs =>
    let b := bestVar fs x xs
    adaptive fuel p ((x::xs).erase b) (stepSplit p b fs)

theorem adaptive_exact (p : Int) (fuel : Nat) (xs : List Nat) (fs : List Factor) (a : Assignment)
    (h : xs.length≤fuel) :
    Congruent p (product (adaptive fuel p xs fs) a) (sumVars xs (product fs) a) := by
  induction fuel generalizing xs fs with
  | zero =>
    have e : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      let b := bestVar fs x xs
      have bm : b∈x::xs := best_var_mem fs x xs
      have bl : ((x::xs).erase b).length≤fuel := by
        rw [List.length_erase_of_mem bm]
        simp at h ⊢
        omega
      have perm := List.perm_cons_erase bm
      change Congruent p (product (adaptive fuel p ((x::xs).erase b) (stepSplit p b fs)) a) _
      rw [sum_vars_perm perm (product fs) a]
      exact (ih ((x::xs).erase b) (stepSplit p b fs) bl).trans
        (sum_vars_congr _ (step_split_exact p b fs) a)

def adaptiveCount (p : Int) (n : Nat) (f : Formula) : Int :=
  modProduct p (adaptive n p (List.range n) (compile f)) (fun _ => false)

theorem adaptive_count_exact {n : Nat} {f : Formula} (h : Bounded n f) (p : Int) :
    adaptiveCount p n f=cubeCount n f%p := by
  unfold adaptiveCount
  rw [mod_product_exact,←sum_compile_count h (fun _ => false)]
  exact adaptive_exact p n _ _ _ (by simp)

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

end PvsNP.CNF.ResidueTable
