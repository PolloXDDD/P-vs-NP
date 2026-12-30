import PvsNP.ResidueElimination

/-! A projected residue table may cease to depend on a variable,
even when its exact integer-valued count still depends on it.
A finite row test certifies this loss of dependence before shrinking
the scope. Every compression is checked for the selected modulus. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable
open InterfaceTable (AgreeOn decode_map mem_words)
open VariableElimination (override)
open ParityProjection (words words_length)
open BooleanPolynomial (Congruent congr_add Bounded cubeCount cubeCount_sat cubeCount_nonneg total_indicator_bound)
open BooleanPolynomial.ModulusCover (smallModulus small_moduli_detect)

def without (x : Nat) (t : Factor) : List Nat := t.scope.filter (· != x)

theorem without_agree {x : Nat} {t : Factor} {a b : Assignment}
    (h : AgreeOn (without x t) a b) (v : Bool) :
    AgreeOn t.scope (override a x v) (override b x v) := by
  intro i hi
  by_cases e : i=x
  · simp [override,e]
  · simp [override,e,h i (List.mem_filter.mpr ⟨hi,by simp [e]⟩)]

def independent (x : Nat) (t : Factor) : Bool :=
  (words (without x t).length).all fun w =>
    let a := InterfaceTable.decode (without x t) w
    t.value (override a x false)==t.value (override a x true)

theorem independent_exact (x : Nat) (t : Factor) :
    independent x t=true ↔ ∀ a : Assignment,
      t.value (override a x false)=t.value (override a x true) := by
  constructor
  · intro h a
    let s := without x t
    let w := s.map a
    have hw : w∈words s.length := by simpa [w] using mem_words w
    have e := List.all_eq_true.mp h w hw
    have eq : t.value (override (InterfaceTable.decode s w) x false)=
        t.value (override (InterfaceTable.decode s w) x true) := by simpa using e
    have ag := decode_map s a
    rw [factor_congr (without_agree ag false),factor_congr (without_agree ag true)] at eq
    exact eq
  · intro h
    apply List.all_eq_true.mpr
    intro w _
    simp [h (InterfaceTable.decode (without x t) w)]

theorem value_override_same (x : Nat) (t : Factor) (a : Assignment) :
    t.value (override a x (a x))=t.value a := by
  apply factor_congr
  intro i hi
  by_cases e : i=x <;> simp [override,e]

theorem independent_drop {x : Nat} {t : Factor} (h : independent x t=true) (a : Assignment) :
    t.value (override a x false)=t.value a := by
  have e := value_override_same x t a
  cases b : a x
  · simpa [b] using e
  · rw [b] at e
    rw [(independent_exact x t).mp h a,e]

def drop (x : Nat) (t : Factor) : Factor :=
  if independent x t then tabulate (without x t) (fun a => t.value (override a x false)) else t

theorem drop_exact (x : Nat) (t : Factor) (a : Assignment) :
    (drop x t).value a=t.value a := by
  unfold drop
  split
  next h =>
    rw [tabulate_exact]
    · exact independent_drop h a
    · intro a b eq
      exact factor_congr (without_agree eq false)
  next => rfl

theorem drop_scope {x : Nat} {t : Factor} {i : Nat} (hi : i∈(drop x t).scope) : i∈t.scope := by
  unfold drop at hi
  split at hi
  · exact (List.mem_filter.mp hi).1
  · exact hi

theorem drop_removes {x : Nat} {t : Factor} (h : independent x t=true) :
    x∉(drop x t).scope := by simp [drop,h,tabulate,without]

def shrinkOn : List Nat → Factor → Factor
  | [],t => t
  | x::xs,t => shrinkOn xs (drop x t)

def shrink (t : Factor) : Factor := shrinkOn t.scope t

theorem shrink_on_exact (xs : List Nat) (t : Factor) (a : Assignment) :
    (shrinkOn xs t).value a=t.value a := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => rw [shrinkOn,ih,drop_exact]

theorem shrink_exact (t : Factor) (a : Assignment) : (shrink t).value a=t.value a :=
  shrink_on_exact _ _ _

theorem shrink_on_scope {xs : List Nat} {t : Factor} {i : Nat} (hi : i∈(shrinkOn xs t).scope) :
    i∈t.scope := by
  induction xs generalizing t with
  | nil => exact hi
  | cons x xs ih => exact drop_scope (ih hi)

theorem shrink_scope {t : Factor} {i : Nat} (hi : i∈(shrink t).scope) : i∈t.scope :=
  shrink_on_scope hi

def stepSlim (p : Int) (x : Nat) (fs : List Factor) : List Factor :=
  shrink (project p x (bucket x fs))::outside x fs

theorem step_slim_exact (p : Int) (x : Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (product (stepSlim p x fs) a)
      (product fs (override a x false)+product fs (override a x true)) := by
  have e : product (stepSlim p x fs) a=product (step p x fs) a := by
    change (shrink (project p x (bucket x fs))).value a*product (outside x fs) a=
      (project p x (bucket x fs)).value a*product (outside x fs) a
    rw [shrink_exact]
  rw [e]
  exact step_exact p x fs a

def eliminateSlim (p : Int) : List Nat → List Factor → List Factor
  | [],fs => fs
  | x::xs,fs => eliminateSlim p xs (stepSlim p x fs)

theorem eliminate_slim_exact (p : Int) (xs : List Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (product (eliminateSlim p xs fs) a) (sumVars xs (product fs) a) := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (stepSlim p x fs)).trans (sum_vars_congr xs (step_slim_exact p x fs) a)

def countSlim (p : Int) (n : Nat) (f : Formula) : Int :=
  modProduct p (eliminateSlim p (List.range n) (compile f)) (fun _ => false)

theorem count_slim_exact {n : Nat} {f : Formula} (h : Bounded n f) (p : Int) :
    countSlim p n f=cubeCount n f%p := by
  unfold countSlim
  rw [mod_product_exact,←sum_compile_count h (fun _ => false)]
  exact eliminate_slim_exact p _ _ _

def satSlim (n : Nat) (f : Formula) : Bool :=
  (List.range (n+1)).any (fun i => countSlim (smallModulus n i) n f != 0)

theorem sat_slim_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    satSlim n f=true ↔ Satisfiable f := by
  unfold satSlim
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,count_slim_exact h]
  constructor <;> rintro ⟨i,hi,ne⟩ <;> exact ⟨i,by omega,ne⟩

theorem sat_slim_all (f : Formula) :
    satSlim (formulaCode f).length f=true ↔ Satisfiable f :=
  sat_slim_correct (fun _ hc _ hl => lit_lt_formula hc hl)

end PvsNP.CNF.ResidueTable
