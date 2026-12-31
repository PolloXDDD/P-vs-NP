import PvsNP.RankSum

/-! A variable-bucket evaluator over cylinder sums. Original clauses
are conditioned before being expanded, so a binary bucket has only
two rank-one branches regardless of its boundary width. -/
set_option autoImplicit false
namespace PvsNP.CNF.RankCube
open VariableElimination (override has strip holds_override absent_index)
open BooleanPolynomial (Congruent congr_add congr_mul residueProduct residueProduct_exact
  Bounded cubeCount cubeCount_sat cubeCount_nonneg total_indicator_bound)
open BooleanPolynomial.ModulusCover (smallModulus small_moduli_detect)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)

def conditionClause (p : Int) (x : Nat) (b : Bool) (c : Clause) : Sum :=
  if has x b c then one p else encodeClause p (strip x c)

theorem conditioned_clause (x : Nat) (b : Bool) (c : Clause) (a : Assignment) :
    InterfaceTable.clauseTest c (override a x b)=
      (InterfaceTable.clauseTest (strip x c) a || has x b c) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,InterfaceTable.clauseTest_exact,InterfaceTable.clauseTest_exact]
  exact holds_override a x b c

theorem condition_clause_exact (p : Int) (x : Nat) (b : Bool) (c : Clause) (a : Assignment) :
    Congruent p (value (conditionClause p x b c) a)
      (indicator (InterfaceTable.clauseTest c (override a x b))) := by
  rw [conditioned_clause]
  unfold conditionClause
  split
  next yes =>
    simp only [yes,Bool.or_true]
    exact one_value p a
  next no =>
    have e : has x b c=false := by cases h : has x b c <;> simp_all
    rw [e,Bool.or_false]
    exact encode_exact p _ a

inductive Factor where
  | clause : Clause → Factor
  | sum : Sum → Factor
  deriving Repr

def Factor.value (t : Factor) (a : Assignment) : Int :=
  match t with
  | .clause c => indicator (InterfaceTable.clauseTest c a)
  | .sum s => RankCube.value s a

def Factor.uses (x : Nat) : Factor → Bool
  | .clause c => has x false c || has x true c
  | .sum s => sumUses x s

theorem factor_absent {x : Nat} {t : Factor} (h : t.uses x=false) (a : Assignment) (b : Bool) :
    t.value (override a x b)=t.value a := by
  cases t with
  | sum s => exact absent_sum h a b
  | clause c =>
    have e : has x false c=false ∧ has x true c=false := by simpa [Factor.uses] using h
    have eq : strip x c=c := VariableElimination.strip_absent e.2 e.1
    cases b <;> simp [Factor.value,conditioned_clause,eq,e]

def condition (p : Int) (x : Nat) (b : Bool) : Factor → Sum
  | .clause c => conditionClause p x b c
  | .sum s => restrict p x b s

theorem condition_exact (p : Int) (x : Nat) (b : Bool) (t : Factor) (a : Assignment) :
    Congruent p (value (condition p x b t) a) (t.value (override a x b)) := by
  cases t with
  | clause c => exact condition_clause_exact p x b c a
  | sum s => exact restrict_value p x b s a

def product (fs : List Factor) (a : Assignment) : Int :=
  (fs.map fun t => t.value a).prod

def bucket (x : Nat) (fs : List Factor) : List Factor := fs.filter (Factor.uses x)
def outside (x : Nat) (fs : List Factor) : List Factor := fs.filter fun t => !t.uses x

theorem split_product (x : Nat) (fs : List Factor) (a : Assignment) :
    product fs a=product (bucket x fs) a*product (outside x fs) a := by
  induction fs with
  | nil => rfl
  | cons t ts ih =>
    cases e : t.uses x
    · simp only [product,bucket,outside,List.filter_cons,e,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.prod_cons] at *
      rw [ih]
      ac_rfl
    · simp only [product,bucket,outside,List.filter_cons,e,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.prod_cons] at *
      rw [ih]
      ac_rfl

theorem outside_unchanged (x : Nat) (fs : List Factor) (a : Assignment) (b : Bool) :
    product (outside x fs) (override a x b)=product (outside x fs) a := by
  unfold product
  congr 1
  apply List.map_congr_left
  intro t ht
  exact factor_absent (by simpa [outside] using (List.mem_filter.mp ht).2) a b

/-- Condition every factor before multiplying. A contradictory
conditioned factor immediately returns the empty sum. -/
def branch (p : Int) (x : Nat) (b : Bool) : List Factor → Sum
  | [] => one p
  | t::ts =>
    let s := condition p x b t
    if s.isEmpty then [] else mul p s (branch p x b ts)

theorem branch_exact (p : Int) (x : Nat) (b : Bool) (fs : List Factor) (a : Assignment) :
    Congruent p (value (branch p x b fs) a) (product fs (override a x b)) := by
  induction fs with
  | nil => exact one_value p a
  | cons t ts ih =>
    simp only [branch]
    split
    next yes =>
      have h := condition_exact p x b t a
      have z : condition p x b t=[] := List.isEmpty_iff.mp yes
      rw [z,value] at h
      have c := congr_mul h (show Congruent p (product ts (override a x b)) (product ts (override a x b)) from rfl)
      simpa [product,value] using c
    next no =>
      exact (mul_value p (condition p x b t) (branch p x b ts) a).trans
        (congr_mul (condition_exact p x b t a) ih)

def project (p : Int) (x : Nat) (fs : List Factor) : Sum :=
  add p (branch p x false fs) (branch p x true fs)

theorem project_exact (p : Int) (x : Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (value (project p x fs) a)
      (product fs (override a x false)+product fs (override a x true)) :=
  (add_value p _ _ a).trans (congr_add (branch_exact p x false fs a) (branch_exact p x true fs a))

def step (p : Int) (x : Nat) (fs : List Factor) : List Factor :=
  .sum (project p x (bucket x fs))::outside x fs

theorem step_exact (p : Int) (x : Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (product (step p x fs) a)
      (product fs (override a x false)+product fs (override a x true)) := by
  change Congruent p (value (project p x (bucket x fs)) a*product (outside x fs) a) _
  rw [split_product x fs (override a x false),split_product x fs (override a x true),
    outside_unchanged,outside_unchanged,←Int.add_mul]
  exact congr_mul (project_exact p x (bucket x fs) a)
    (show Congruent p (product (outside x fs) a) (product (outside x fs) a) from rfl)

def eliminate (p : Int) : List Nat → List Factor → List Factor
  | [],fs => fs
  | x::xs,fs => eliminate p xs (step p x fs)

theorem eliminate_exact (p : Int) (xs : List Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (product (eliminate p xs fs) a) (ResidueTable.sumVars xs (product fs) a) := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (step p x fs)).trans (ResidueTable.sum_vars_congr xs (step_exact p x fs) a)

def compile (f : Formula) : List Factor := f.map Factor.clause

theorem compile_product (f : Formula) (a : Assignment) :
    product (compile f) a=ResidueTable.product (ResidueTable.compile f) a := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change indicator (InterfaceTable.clauseTest c a)*product (compile cs) a=
      (ResidueTable.clauseFactor c).value a*ResidueTable.product (ResidueTable.compile cs) a
    rw [ResidueTable.clause_factor_exact,ih]

def modValue (p : Int) : Sum → Assignment → Int
  | [],_ => 0
  | t::ts,a => ((t.2*eval t.1 a)%p+modValue p ts a)%p

theorem mod_value_exact (p : Int) (s : Sum) (a : Assignment) :
    modValue p s a=value s a%p := by
  induction s with
  | nil => simp [modValue,value]
  | cons t ts ih =>
    simp only [modValue,value,ih]
    rw [←Int.add_emod]

def factorMod (p : Int) (t : Factor) (a : Assignment) : Int :=
  match t with
  | .clause c => indicator (InterfaceTable.clauseTest c a)%p
  | .sum s => modValue p s a

theorem factor_mod_exact (p : Int) (t : Factor) (a : Assignment) :
    factorMod p t a=t.value a%p := by
  cases t with
  | clause c => rfl
  | sum s => exact mod_value_exact p s a

def modProduct (p : Int) (fs : List Factor) (a : Assignment) : Int :=
  residueProduct p (fs.map fun t => factorMod p t a)

theorem mod_product_exact (p : Int) (fs : List Factor) (a : Assignment) :
    modProduct p fs a=product fs a%p := by
  unfold modProduct
  rw [residueProduct_exact]
  induction fs with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.prod_cons,product,factor_mod_exact] at *
    rw [Int.mul_emod _ _ p,Int.emod_emod,ih,←Int.mul_emod]

def count (p : Int) (n : Nat) (f : Formula) : Int :=
  modProduct p (eliminate p (List.range n) (compile f)) (fun _ => false)

theorem count_exact {n : Nat} {f : Formula} (h : Bounded n f) (p : Int) :
    count p n f=cubeCount n f%p := by
  unfold count
  rw [mod_product_exact,←ResidueTable.sum_compile_count h (fun _ => false)]
  exact (eliminate_exact p _ _ _).trans
    (by rw [ResidueTable.sum_vars_pointwise _ (compile_product f)])

def sat (n : Nat) (f : Formula) : Bool :=
  (List.range (n+1)).any (fun i => count (smallModulus n i) n f != 0)

theorem sat_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    sat n f=true ↔ Satisfiable f := by
  unfold sat
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,count_exact h]
  constructor <;> rintro ⟨i,hi,ne⟩ <;> exact ⟨i,by omega,ne⟩

theorem sat_all (f : Formula) :
    sat (formulaCode f).length f=true ↔ Satisfiable f :=
  sat_correct (fun _ hc _ hl => lit_lt_formula hc hl)

end PvsNP.CNF.RankCube
