import PvsNP.BooleanPCTranslation

/-! Restriction of a square-free polynomial by one variable.
The coordinate stays in the ambient width, but is cleared in each
surviving monomial. Restriction preserves a maximum-degree
coefficient whose support omits the restricted variable. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)

def restrictPoly (i : Nat) (b : Bool) (p : Poly) : Poly :=
  (p.filter fun t => !value t.1 i || b).map fun t => (t.1.set i false,t.2)

theorem set_value {a : Bits} {i : Nat} (hi : i<a.length) (b : Bool) :
    value (a.set i b) i=b := by
  simp [value,List.getElem?_set_self hi]

theorem set_other {a : Bits} {i j : Nat} (ne : i≠j) (b : Bool) :
    value (a.set i b) j=value a j := by
  simp [value,List.getElem?_set_ne ne]

theorem clear_weight (s : Bits) (i : Nat) :
    weight (s.set i false)+(if value s i then 1 else 0)=weight s := by
  induction s generalizing i with
  | nil => simp [weight,value]
  | cons x xs ih =>
    cases i with
    | zero => simp [weight,List.set_cons_zero,value,Nat.add_comm]
    | succ i =>
      have h := ih i
      change (if x then 1 else 0)+weight (xs.set i false)+(if value xs i then 1 else 0)=
        (if x then 1 else 0)+weight xs
      omega

theorem clear_of_false (s : Bits) (i : Nat) (h : value s i=false) : s.set i false=s := by
  induction s generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      have e : x=false := h
      simp [e]
    | succ i =>
      change value xs i=false at h
      simp [List.set_cons_succ,ih i h]

theorem contained_set {s a : Bits} {i : Nat} (len : s.length=a.length)
    (hi : i<a.length) (b : Bool) :
    contained s (a.set i b)= ((!value s i || b) && contained (s.set i false) a) := by
  induction s generalizing a i with
  | nil => simp at len; simp [←len] at hi
  | cons x xs ih =>
    cases a with
    | nil => simp at len
    | cons y ys =>
      cases i with
      | zero => cases x <;> cases b <;> simp [contained,value,List.set_cons_zero]
      | succ i =>
        have tl : xs.length=ys.length := by simpa using len
        have lt : i<ys.length := by simpa using hi
        change ((!x || y) && contained xs (ys.set i b)) =
          ((!value xs i || b) && ((!x || y) && contained (xs.set i false) ys))
        rw [ih tl lt]
        cases x <;> cases y <;> cases b <;> cases value xs i <;>
          cases contained (xs.set i false) ys <;> rfl

theorem eval_restrict {n : Nat} {p : Poly} {a : Bits} (fit : Fits n p)
    (al : a.length=n) {i : Nat} (hi : i<n) (b : Bool) :
    eval a (restrictPoly i b p)=eval (a.set i b) p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun u hu => fit u (by simp [hu]))
    have e := contained_set (s := t.1) (a := a) (i := i) (b := b) ((fit t (by simp)).trans al.symm) (by omega)
    unfold restrictPoly
    rw [List.filter_cons]
    cases keep : (!value t.1 i || b)
    · simp only [Bool.false_eq_true,ite_false]
      change eval a (restrictPoly i b ts)=_
      rw [tail,eval,e,keep]
      simp [indicator]
    · simp only [ite_true,List.map_cons,eval]
      change t.2*indicator (contained (t.1.set i false) a)+eval a (restrictPoly i b ts)=_
      rw [tail,e,keep]
      simp

theorem restrict_cap {n d : Nat} {p : Poly} (h : degreeOK n d p=true) (i : Nat) (b : Bool) :
    degreeOK n d (restrictPoly i b p)=true := by
  apply degreeOK_iff.mpr
  obtain ⟨fit,cap⟩ := degreeOK_iff.mp h
  constructor
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact (List.length_set).trans (fit u (List.mem_filter.mp hu).1)
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have w := clear_weight u.1 i
    have deg := cap u (List.mem_filter.mp hu).1
    change weight (u.1.set i false)≤d
    omega

/-- A support of maximal weight is unaffected by restricting a
variable absent from it. No term containing that variable could
shrink to this support, since its weight would have been larger. -/
theorem restrict_top_coefficient {p : Poly} {s : Bits} {i : Nat} (absent : value s i=false)
    (maximal : ∀ t∈p,weight t.1≤weight s) (b : Bool) :
    coefficient s (restrictPoly i b p)=coefficient s p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have high := maximal t (by simp)
    have tail := ih (fun u hu => maximal u (by simp [hu]))
    have no (h : value t.1 i=true) : t.1≠s := by
      intro e
      rw [e,absent] at h
      contradiction
    unfold restrictPoly
    rw [List.filter_cons]
    cases bit : value t.1 i
    · simp only [Bool.not_false,Bool.true_or,ite_true,List.map_cons,coefficient]
      rw [clear_of_false _ _ bit]
      change _+coefficient s (restrictPoly i b ts)=_
      rw [tail]
    · cases b
      · simp only [Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false]
        change coefficient s (restrictPoly i false ts)=_
        rw [tail,coefficient]
        simp [no bit]
      · simp only [Bool.not_true,Bool.false_or,ite_true,List.map_cons,coefficient]
        have neq : t.1.set i false≠s := by
          intro e
          have w := clear_weight t.1 i
          rw [e,bit] at w
          simp at w
          omega
        change (if t.1.set i false=s then t.2 else 0)+coefficient s (restrictPoly i true ts)=_
        rw [tail]
        simp [neq,no bit]

theorem cleared_value (a : Bits) (i : Nat) : value (a.set i false) i=false := by
  by_cases lt : i<a.length
  · exact set_value lt false
  · have le : a.length≤i := by omega
    simp [value,lt]

theorem restriction_omits {p : Poly} {i : Nat} {b : Bool} {s : Bits}
    (occ : value s i=true) : coefficient s (restrictPoly i b p)=0 := by
  apply coefficient_absent
  intro t ht e
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  have zero := cleared_value u.1 i
  change u.1.set i false=s at e
  rw [e,occ] at zero
  contradiction

/-- Restriction never creates a new coefficient on the old top
degree layer. Consequently every ordering within a fixed degree
keeps the same chosen leader if that leader omits the variable. -/
theorem restrict_top_zero {p : Poly} {s : Bits} {i : Nat} {b : Bool}
    (maximal : ∀ t∈p,weight t.1≤weight s)
    (zero : odd (coefficient s p)=false) :
    odd (coefficient s (restrictPoly i b p))=false := by
  cases e : value s i
  · rw [restrict_top_coefficient e maximal b]
    exact zero
  · rw [restriction_omits e]
    rfl

def TopZeros (w : Nat) (p q : Poly) : Prop :=
  ∀ t : Bits,weight t=w → odd (coefficient t p)=false → odd (coefficient t q)=false

theorem top_zeros_restrict {n w : Nat} {p : Poly} (cap : degreeOK n w p=true) (i : Nat) (b : Bool) :
    TopZeros w p (restrictPoly i b p) := by
  intro t tw z
  exact restrict_top_zero (fun u hu => by rw [tw]; exact (degreeOK_iff.mp cap).2 u hu) z

theorem top_zeros_trans {w : Nat} {p q r : Poly}
    (h : TopZeros w p q) (g : TopZeros w q r) : TopZeros w p r :=
  fun t tw z => g t tw (h t tw z)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
