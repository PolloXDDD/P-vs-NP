import PvsNP.UnaryPortfolio
import PvsNP.UnaryAdaptive

/-! One exact scalar contraction theorem for any certified sum compressor. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight.Compression
open VariableElimination (override has strip)
open BooleanPolynomial (Congruent congr_add congr_mul Bounded cubeCount cubeCount_sat cubeCount_nonneg total_indicator_bound)
open BooleanPolynomial.ModulusCover (smallModulus small_moduli_detect)

structure Compressor where
  run : Int → Sum → Sum
  exact : ∀ p s a, Congruent p (value (run p s) a) (value s a)

def projective : Compressor := ⟨Projective.compress,Projective.compress_value⟩
def portfolio : Compressor := ⟨Portfolio.compress,Portfolio.compress_value⟩
def baseline : Compressor := ⟨UnaryWeight.compress,UnaryWeight.compress_value⟩

variable (alg : Compressor)

def add (p : Int) (s t : Sum) : Sum := alg.run p (s++t)

theorem add_value (p : Int) (s t : Sum) (a : Assignment) :
    Congruent p (value (add alg p s t) a) (value s a+value t a) := by
  rw [←value_append]
  exact alg.exact p _ a

def mul (p : Int) (s t : Sum) : Sum := alg.run p (rawMul p s t)

theorem mul_value (p : Int) (s t : Sum) (a : Assignment) :
    Congruent p (value (mul alg p s t) a) (value s a*value t a) :=
  (alg.exact p _ a).trans (raw_mul_value p s t a)

def restrict (p : Int) (x : Nat) (b : Bool) (s : Sum) : Sum :=
  alg.run p (s.map (restrictTerm p x b))

theorem restrict_value (p : Int) (x : Nat) (b : Bool) (s : Sum) (a : Assignment) :
    Congruent p (value (restrict alg p x b s) a) (value s (override a x b)) :=
  (alg.exact p _ a).trans (restrict_raw_value p x b s a)

def condition (p : Int) (x : Nat) (b : Bool) : Factor → Sum
  | .clause c => alg.run p (conditionClause p x b c)
  | .sum s => restrict alg p x b s

theorem condition_exact (p : Int) (x : Nat) (b : Bool) (t : Factor) (a : Assignment) :
    Congruent p (value (condition alg p x b t) a) (t.value (override a x b)) := by
  cases t with
  | clause c => exact (alg.exact p _ a).trans (condition_clause_exact p x b c a)
  | sum s => exact restrict_value alg p x b s a

/-- Condition every factor before multiplying. A contradictory
conditioned factor immediately returns the empty sum. -/
def branch (p : Int) (x : Nat) (b : Bool) : List Factor → Sum
  | [] => one p
  | t::ts =>
    let s := condition alg p x b t
    if s.isEmpty then [] else mul alg p s (branch p x b ts)

theorem branch_exact (p : Int) (x : Nat) (b : Bool) (fs : List Factor) (a : Assignment) :
    Congruent p (value (branch alg p x b fs) a) (factorProduct fs (override a x b)) := by
  induction fs with
  | nil => exact one_value p a
  | cons t ts ih =>
    simp only [branch]
    split
    next yes =>
      have h := condition_exact alg p x b t a
      have z : condition alg p x b t=[] := List.isEmpty_iff.mp yes
      rw [z,value] at h
      have c := congr_mul h (show Congruent p (factorProduct ts (override a x b)) (factorProduct ts (override a x b)) from rfl)
      simpa [factorProduct,value] using c
    next no =>
      exact (mul_value alg p (condition alg p x b t) (branch alg p x b ts) a).trans
        (congr_mul (condition_exact alg p x b t a) ih)

def project (p : Int) (x : Nat) (fs : List Factor) : Sum :=
  add alg p (branch alg p x false fs) (branch alg p x true fs)

theorem project_exact (p : Int) (x : Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (value (project alg p x fs) a)
      (factorProduct fs (override a x false)+factorProduct fs (override a x true)) :=
  (add_value alg p _ _ a).trans (congr_add (branch_exact alg p x false fs a) (branch_exact alg p x true fs a))

def step (p : Int) (x : Nat) (fs : List Factor) : List Factor :=
  .sum (project alg p x (bucket x fs))::outside x fs

theorem step_exact (p : Int) (x : Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (factorProduct (step alg p x fs) a)
      (factorProduct fs (override a x false)+factorProduct fs (override a x true)) := by
  change Congruent p (value (project alg p x (bucket x fs)) a*factorProduct (outside x fs) a) _
  rw [split_product x fs (override a x false),split_product x fs (override a x true),
    outside_unchanged,outside_unchanged,←Int.add_mul]
  exact congr_mul (project_exact alg p x (bucket x fs) a)
    (show Congruent p (factorProduct (outside x fs) a) (factorProduct (outside x fs) a) from rfl)

def eliminate (p : Int) : List Nat → List Factor → List Factor
  | [],fs => fs
  | x::xs,fs => eliminate p xs (step alg p x fs)

theorem eliminate_exact (p : Int) (xs : List Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (factorProduct (eliminate alg p xs fs) a) (ResidueTable.sumVars xs (factorProduct fs) a) := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (step alg p x fs)).trans (ResidueTable.sum_vars_congr xs (step_exact alg p x fs) a)

def count (p : Int) (n : Nat) (f : Formula) : Int :=
  factorModProduct p (eliminate alg p (List.range n) (compile f)) (fun _ => false)

theorem count_exact {n : Nat} {f : Formula} (h : Bounded n f) (p : Int) :
    count alg p n f=cubeCount n f%p := by
  unfold count
  rw [factor_mod_product_exact,←ResidueTable.sum_compile_count h (fun _ => false)]
  exact (eliminate_exact alg p _ _ _).trans
    (by rw [ResidueTable.sum_vars_pointwise _ (compile_product f)])

def sat (n : Nat) (f : Formula) : Bool :=
  (List.range (n+1)).any (fun i => count alg (smallModulus n i) n f != 0)

theorem sat_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    sat alg n f=true ↔ Satisfiable f := by
  unfold sat
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,count_exact alg h]
  constructor <;> rintro ⟨i,hi,ne⟩ <;> exact ⟨i,by omega,ne⟩

theorem sat_all (f : Formula) :
    sat alg (formulaCode f).length f=true ↔ Satisfiable f :=
  sat_correct alg (fun _ hc _ hl => lit_lt_formula hc hl)

end PvsNP.CNF.UnaryWeight.Compression
