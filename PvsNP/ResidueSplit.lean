import PvsNP.ResidueShrink

/-! Rank-one separation of a Boolean variable from a residue table.
The candidate is built from a pivot row and a unit inverse. A complete
finite identity test certifies the factorization. Composite moduli are
allowed; absence of a unit pivot merely prevents this optimization. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResidueTable
open InterfaceTable (AgreeOn decode_map mem_words)
open ParityProjection (words)
open VariableElimination (override)
open BooleanPolynomial (Congruent congr_mul)
open BooleanPolynomial (Bounded cubeCount cubeCount_sat cubeCount_nonneg total_indicator_bound)
open BooleanPolynomial.ModulusCover (smallModulus small_moduli_detect)

def leftSlice (p : Int) (x : Nat) (t : Factor) (base : Assignment) : Factor :=
  tabulate [x] fun a => t.value (override base x (a x))%p

def rightSlice (p : Int) (x : Nat) (t : Factor) (base : Assignment) (q : Int) : Factor :=
  tabulate (without x t) fun a => (q*t.value (override a x (base x)))%p

theorem left_slice_exact (p : Int) (x : Nat) (t : Factor) (base a : Assignment) :
    (leftSlice p x t base).value a=t.value (override base x (a x))%p := by
  unfold leftSlice
  apply tabulate_exact
  intro a b h
  rw [h x (by simp)]

theorem right_slice_exact (p : Int) (x : Nat) (t : Factor) (base a : Assignment) (q : Int) :
    (rightSlice p x t base q).value a=(q*t.value (override a x (base x)))%p := by
  unfold rightSlice
  apply tabulate_exact
  intro a b h
  rw [factor_congr (without_agree h (base x))]

theorem left_scope (p : Int) (x : Nat) (t : Factor) (base : Assignment) :
    (leftSlice p x t base).scope=[x] := rfl

theorem right_scope (p : Int) (x : Nat) (t : Factor) (base : Assignment) (q : Int) :
    (rightSlice p x t base q).scope=without x t := rfl

/-- The usual cross-product identity is sufficient over arbitrary
residue rings when the chosen pivot has an inverse. -/
theorem pivot_identity {p : Int} {x : Nat} {t : Factor} {base a : Assignment} {q : Int}
    (unit : Congruent p (q*t.value base) 1)
    (cross : Congruent p (t.value (override base x (a x))*t.value (override a x (base x)))
      (t.value base*t.value a)) :
    Congruent p ((leftSlice p x t base).value a*(rightSlice p x t base q).value a) (t.value a) := by
  rw [left_slice_exact,right_slice_exact]
  have c := congr_mul (show Congruent p q q from rfl) cross
  have d := congr_mul unit (show Congruent p (t.value a) (t.value a) from rfl)
  have a1 : q*(t.value (override base x (a x))*t.value (override a x (base x)))=
      t.value (override base x (a x))*(q*t.value (override a x (base x))) := by ac_rfl
  have a2 : q*(t.value base*t.value a)=(q*t.value base)*t.value a := by ac_rfl
  rw [a1,a2] at c
  have e : Congruent p (t.value (override base x (a x))%p*((q*t.value (override a x (base x)))%p))
      (t.value (override base x (a x))*(q*t.value (override a x (base x)))) := by
    unfold Congruent
    rw [←Int.mul_emod]
  exact e.trans (c.trans (by simpa only [Int.one_mul,Congruent] using d))

def splitTest (p : Int) (x : Nat) (t : Factor) (l r : Factor) : Bool :=
  t.scope.contains x && (words t.scope.length).all fun w =>
    let a := InterfaceTable.decode t.scope w
    (l.value a*r.value a)%p==t.value a%p

theorem split_test_exact {p : Int} {x : Nat} {t l r : Factor}
    (ls : l.scope=[x]) (rs : r.scope=without x t) (h : splitTest p x t l r=true)
    (a : Assignment) : Congruent p (l.value a*r.value a) (t.value a) := by
  have e := Bool.and_eq_true_iff.mp h
  let w := t.scope.map a
  have hw : w∈words t.scope.length := by simpa [w] using mem_words w
  have eq := List.all_eq_true.mp e.2 w hw
  have ag := decode_map t.scope a
  have xl : AgreeOn l.scope (InterfaceTable.decode t.scope w) a := by
    rw [ls]
    intro i hi
    have ex : i=x := by simpa using hi
    subst i
    exact ag x (by simpa using e.1)
  have xr : AgreeOn r.scope (InterfaceTable.decode t.scope w) a := by
    rw [rs]
    intro i hi
    exact ag i (List.mem_filter.mp hi).1
  have h1 := factor_congr xl
  have h2 := factor_congr xr
  have h3 := factor_congr (t := t) ag
  unfold Congruent
  change ((l.value (InterfaceTable.decode t.scope w)*r.value (InterfaceTable.decode t.scope w))%p==
      t.value (InterfaceTable.decode t.scope w)%p)=true at eq
  rw [h1,h2,h3] at eq
  simpa using eq

def pivotCandidates (p : Int) (t : Factor) : List (Bits × Int) :=
  (words t.scope.length).flatMap fun w =>
    (List.range p.toNat).map fun q => (w,Int.ofNat q)

/-- Search only for a unit pivot, not for a general factorization.
Every proposed split is independently checked over all rows. -/
def splitOne (p : Int) (x : Nat) (t : Factor) : Option (Factor × Factor) :=
  match (pivotCandidates p t).find? (fun k =>
    (k.2*t.value (InterfaceTable.decode t.scope k.1))%p==1%p) with
  | none => none
  | some (w,q) =>
    let base := InterfaceTable.decode t.scope w
    let l := leftSlice p x t base
    let r := rightSlice p x t base q
    if splitTest p x t l r then some (l,r) else none

theorem split_one_sound {p : Int} {x : Nat} {t l r : Factor}
    (h : splitOne p x t=some (l,r)) (a : Assignment) :
    Congruent p (l.value a*r.value a) (t.value a) := by
  unfold splitOne at h
  cases e : (pivotCandidates p t).find? (fun k =>
    (k.2*t.value (InterfaceTable.decode t.scope k.1))%p==1%p) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨w,q⟩ := z
    simp only [e] at h
    split at h
    next yes =>
      have eq := Option.some.inj h
      cases eq
      exact split_test_exact (left_scope ..) (right_scope ..) yes a
    next no => contradiction

theorem split_one_scopes {p : Int} {x : Nat} {t l r : Factor}
    (h : splitOne p x t=some (l,r)) :
    l.scope=[x] ∧ r.scope=without x t := by
  unfold splitOne at h
  cases e : (pivotCandidates p t).find? (fun k =>
    (k.2*t.value (InterfaceTable.decode t.scope k.1))%p==1%p) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨w,q⟩ := z
    simp only [e] at h
    split at h
    next yes =>
      have eq := Option.some.inj h
      cases eq
      exact ⟨rfl,rfl⟩
    next => contradiction

def peel (p : Int) : List Nat → Factor → List Factor
  | [],t => [t]
  | x::xs,t =>
    match splitOne p x t with
    | none => peel p xs t
    | some (l,r) => l::peel p xs r

def factorize (p : Int) (t : Factor) : List Factor := peel p t.scope t

theorem peel_exact (p : Int) (xs : List Nat) (t : Factor) (a : Assignment) :
    Congruent p (product (peel p xs t) a) (t.value a) := by
  induction xs generalizing t with
  | nil => simp [peel,product,Congruent]
  | cons x xs ih =>
    unfold peel
    cases e : splitOne p x t with
    | none => exact ih t
    | some z =>
      obtain ⟨l,r⟩ := z
      change Congruent p (l.value a*product (peel p xs r) a) _
      exact (congr_mul (show Congruent p (l.value a) (l.value a) from rfl) (ih r)).trans
        (split_one_sound e a)

theorem factorize_exact (p : Int) (t : Factor) (a : Assignment) :
    Congruent p (product (factorize p t) a) (t.value a) :=
  peel_exact p _ _ _

theorem product_append (fs gs : List Factor) (a : Assignment) :
    product (fs++gs) a=product fs a*product gs a := by simp [product,List.prod_append]

def stepSplit (p : Int) (x : Nat) (fs : List Factor) : List Factor :=
  factorize p (shrink (project p x (bucket x fs)))++outside x fs

theorem step_split_exact (p : Int) (x : Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (product (stepSplit p x fs) a)
      (product fs (override a x false)+product fs (override a x true)) := by
  rw [stepSplit,product_append]
  have h := factorize_exact p (shrink (project p x (bucket x fs))) a
  rw [shrink_exact] at h
  exact (congr_mul h (show Congruent p (product (outside x fs) a) (product (outside x fs) a) from rfl)).trans
    (step_exact p x fs a)

def eliminateSplit (p : Int) : List Nat → List Factor → List Factor
  | [],fs => fs
  | x::xs,fs => eliminateSplit p xs (stepSplit p x fs)

theorem eliminate_split_exact (p : Int) (xs : List Nat) (fs : List Factor) (a : Assignment) :
    Congruent p (product (eliminateSplit p xs fs) a) (sumVars xs (product fs) a) := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (stepSplit p x fs)).trans (sum_vars_congr xs (step_split_exact p x fs) a)

def countSplit (p : Int) (n : Nat) (f : Formula) : Int :=
  modProduct p (eliminateSplit p (List.range n) (compile f)) (fun _ => false)

theorem count_split_exact {n : Nat} {f : Formula} (h : Bounded n f) (p : Int) :
    countSplit p n f=cubeCount n f%p := by
  unfold countSplit
  rw [mod_product_exact,←sum_compile_count h (fun _ => false)]
  exact eliminate_split_exact p _ _ _

def satSplit (n : Nat) (f : Formula) : Bool :=
  (List.range (n+1)).any (fun i => countSplit (smallModulus n i) n f != 0)

theorem sat_split_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    satSplit n f=true ↔ Satisfiable f := by
  unfold satSplit
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,count_split_exact h]
  constructor <;> rintro ⟨i,hi,ne⟩ <;> exact ⟨i,by omega,ne⟩

theorem sat_split_all (f : Formula) :
    satSplit (formulaCode f).length f=true ↔ Satisfiable f :=
  sat_split_correct (fun _ hc _ hl => lit_lt_formula hc hl)

end PvsNP.CNF.ResidueTable
