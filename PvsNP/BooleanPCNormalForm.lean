import PvsNP.BooleanPCSupportAxioms

/-! Finite triangular normal forms over F₂. Coordinates increase
with the chosen monomial order. This is a classical existence
construction, not a polynomial-time normal-form algorithm. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure.Triangular

abbrev Vector := Nat → Bool

def zero : Vector := fun _ => false
def add (p q : Vector) : Vector := fun i => p i ^^ q i
def Below (k : Nat) (p : Vector) : Prop := ∀ i, k ≤ i → p i=false

structure Space where
  mem : Vector → Prop
  zero_mem : mem zero
  add_mem : ∀ {p q}, mem p → mem q → mem (add p q)

def Pivot (S : Space) (i : Nat) : Prop :=
  ∃ p, S.mem p ∧ p i=true ∧ Below (i+1) p

theorem add_comm (p q : Vector) : add p q=add q p := by
  funext i
  simp [add,Bool.xor_comm]

theorem add_assoc (p q r : Vector) : add (add p q) r=add p (add q r) := by
  funext i
  simp [add]

theorem add_self (p : Vector) : add p p=zero := by
  funext i
  simp [add,zero]

theorem add_zero (p : Vector) : add p zero=p := by
  funext i
  simp [add,zero]

theorem cancel (p q : Vector) : add p (add p q)=q := by
  funext i
  cases hp : p i <;> cases hq : q i <;> simp [add,hp,hq]

theorem below_add {k : Nat} {p q : Vector} (hp : Below k p) (hq : Below k q) :
    Below k (add p q) := by
  intro i hi
  simp [add,hp i hi,hq i hi]

theorem below_mono {k l : Nat} {p : Vector} (hp : Below k p) (h : k≤l) :
    Below l p := fun i hi => hp i (by omega)

noncomputable def pivotRow (S : Space) (i : Nat) : Vector := by
  classical
  exact if h : Pivot S i then Classical.choose h else zero

theorem row_spec {S : Space} {i : Nat} (h : Pivot S i) :
    S.mem (pivotRow S i) ∧ pivotRow S i i=true ∧ Below (i+1) (pivotRow S i) := by
  classical
  simpa [pivotRow,h] using Classical.choose_spec h

theorem row_mem (S : Space) (i : Nat) : S.mem (pivotRow S i) := by
  classical
  by_cases h : Pivot S i
  · exact (row_spec h).1
  · simpa [pivotRow,h] using S.zero_mem

theorem row_below (S : Space) (i : Nat) : Below (i+1) (pivotRow S i) := by
  classical
  by_cases h : Pivot S i
  · exact (row_spec h).2.2
  · simp [pivotRow,h,Below,zero]

noncomputable def step (S : Space) (i : Nat) (p : Vector) : Vector :=
  if p i then add p (pivotRow S i) else p

theorem step_high (S : Space) (i j : Nat) (p : Vector) (h : i<j) :
    step S i p j=p j := by
  unfold step
  split
  · simp [add,row_below S i j (by omega)]
  · rfl

theorem step_clear {S : Space} {i : Nat} (h : Pivot S i) (p : Vector) :
    step S i p i=false := by
  unfold step
  split
  · rename_i b
    simp [add,b,(row_spec h).2.1]
  · rename_i b
    simpa using b

theorem step_diff (S : Space) (i : Nat) (p : Vector) :
    S.mem (add p (step S i p)) := by
  unfold step
  split
  · rw [cancel]
    exact row_mem S i
  · rw [add_self]
    exact S.zero_mem

noncomputable def normal (S : Space) : Nat → Vector → Vector
  | 0,p => p
  | k+1,p => normal S k (step S k p)

theorem normal_high (S : Space) (k : Nat) (p : Vector) (i : Nat) (h : k≤i) :
    normal S k p i=p i := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [normal,ih _ (by omega),step_high S k i p (by omega)]

theorem normal_below {S : Space} {k : Nat} {p : Vector} (h : Below k p) :
    Below k (normal S k p) := by
  intro i hi
  rw [normal_high S k p i hi,h i hi]

theorem normal_diff (S : Space) (k : Nat) (p : Vector) :
    S.mem (add p (normal S k p)) := by
  induction k generalizing p with
  | zero => simpa [normal,add_self] using S.zero_mem
  | succ k ih =>
    rw [normal]
    have e := S.add_mem (step_diff S k p) (ih (step S k p))
    rwa [add_assoc,cancel] at e

def Reduced (S : Space) (p : Vector) : Prop :=
  ∀ i, Pivot S i → p i=false

theorem normal_clears {S : Space} {k i : Nat} (lt : i<k)
    (pivot : Pivot S i) (p : Vector) : normal S k p i=false := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [normal]
    by_cases eq : i=k
    · subst i
      rw [normal_high S k _ k (Nat.le_refl _)]
      exact step_clear pivot p
    · exact ih (by omega) (step S k p)

theorem normal_reduced {S : Space} {k : Nat} {p : Vector} (h : Below k p) :
    Reduced S (normal S k p) := by
  intro i pivot
  by_cases lt : i<k
  · exact normal_clears lt pivot p
  · rw [normal_high S k p i (by omega)]
    exact h i (by omega)

theorem reduced_add {S : Space} {p q : Vector}
    (hp : Reduced S p) (hq : Reduced S q) : Reduced S (add p q) := by
  intro i hi
  simp [add,hp i hi,hq i hi]

theorem below_zero {S : Space} {k : Nat} {p : Vector} (h : Below k p)
    (red : Reduced S p) (mem : S.mem p) : p=zero := by
  induction k with
  | zero =>
    funext i
    exact h i (Nat.zero_le _)
  | succ k ih =>
    apply ih
    intro i hi
    by_cases eq : i=k
    · subst i
      cases bit : p k
      · rfl
      · have pivot : Pivot S k := ⟨p,mem,bit,h⟩
        rw [red k pivot] at bit
        contradiction
    · exact h i (by omega)

theorem eq_of_add_zero {p q : Vector} (h : add p q=zero) : p=q := by
  rw [←cancel p q,h,add_zero]

theorem mem_add_swap {S : Space} {p q r : Vector}
    (h : S.mem (add p q)) (h' : S.mem (add p r)) : S.mem (add q r) := by
  have z := S.add_mem h h'
  rw [add_comm p q,add_assoc,cancel] at z
  exact z

theorem unique {S : Space} {k : Nat} {p q r : Vector}
    (qk : Below k q) (rk : Below k r) (qr : Reduced S q) (rr : Reduced S r)
    (hq : S.mem (add p q)) (hr : S.mem (add p r)) : q=r :=
  eq_of_add_zero (below_zero (below_add qk rk) (reduced_add qr rr) (mem_add_swap hq hr))

theorem normal_unique {S : Space} {k : Nat} {p q : Vector}
    (pk : Below k p) (qk : Below k q) (qr : Reduced S q)
    (h : S.mem (add p q)) : normal S k p=q :=
  unique (normal_below pk) qk (normal_reduced pk) qr (normal_diff S k p) h

theorem normal_linear {S : Space} {k : Nat} {p q : Vector}
    (pk : Below k p) (qk : Below k q) :
    normal S k (add p q)=add (normal S k p) (normal S k q) := by
  apply normal_unique (below_add pk qk) (below_add (normal_below pk) (normal_below qk))
    (reduced_add (normal_reduced pk) (normal_reduced qk))
  have e := S.add_mem (normal_diff S k p) (normal_diff S k q)
  have eq : add (add p (normal S k p)) (add q (normal S k q)) =
      add (add p q) (add (normal S k p) (normal S k q)) := by
    funext i
    simp [add,Bool.xor_left_comm]
  rwa [eq] at e

theorem normal_zero (S : Space) (k : Nat) : normal S k zero=zero :=
  normal_unique (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by simpa [add_self] using S.zero_mem)

theorem normal_kernel {S : Space} {k : Nat} {p : Vector} (pk : Below k p) :
    normal S k p=zero ↔ S.mem p := by
  constructor
  · intro h
    have e := normal_diff S k p
    rwa [h,add_zero] at e
  · intro mem
    apply normal_unique pk (fun _ _ => rfl) (fun _ _ => rfl)
    change S.mem (add p zero)
    rwa [add_zero]

theorem normal_idempotent {S : Space} {k : Nat} {p : Vector} (pk : Below k p) :
    normal S k (normal S k p)=normal S k p :=
  normal_unique (normal_below pk) (normal_below pk) (normal_reduced pk)
    (by simpa [add_self] using S.zero_mem)

/-- The reduction is degree-nonincreasing for *every* prefix of
the coordinate order, not just the ambient width. -/
theorem normal_prefix {S : Space} {k l : Nat} {p : Vector}
    (pk : Below k p) : Below k (normal S l p) := by
  induction l generalizing p with
  | zero => exact pk
  | succ l ih =>
    rw [normal]
    apply ih
    by_cases lt : l<k
    · intro i hi
      rw [step_high S l i p (by omega),pk i hi]
    · have b : p l=false := pk l (by omega)
      simpa [step,b] using pk

/-- If all pivots of a representative remain irreducible in a
larger ideal, the two local normal forms agree. -/
theorem normal_nested {S T : Space} {k : Nat} {p : Vector}
    (pk : Below k p) (inc : ∀ x,S.mem x → T.mem x)
    (stable : Reduced T (normal S k p)) :
    normal T k p=normal S k p :=
  normal_unique pk (normal_below pk) stable (inc _ (normal_diff S k p))

def Allowed (Q : Nat → Prop) (p : Vector) : Prop :=
  ∀ i, p i=true → Q i

theorem allowed_add {Q : Nat → Prop} {p q : Vector}
    (hp : Allowed Q p) (hq : Allowed Q q) : Allowed Q (add p q) := by
  intro i h
  cases a : p i <;> cases b : q i <;> simp [add,a,b] at h
  · exact hq i b
  · exact hp i a

def PivotClosed (S : Space) (Q : Nat → Prop) : Prop :=
  ∀ i, Q i → Pivot S i → ∃ v, S.mem v ∧ v i=true ∧ Below (i+1) v ∧ Allowed Q v

/-- Reduce only with witnesses supported on the permitted
coordinates. Irreducible high coordinates are left untouched.
The resulting representative is the same canonical normal form. -/
theorem exists_allowed_remainder {S : Space} {Q : Nat → Prop}
    (closed : PivotClosed S Q) (k N : Nat) (kn : k≤N) {p : Vector}
    (pk : Below N p) (allowed : Allowed Q p)
    (high : ∀ i, k≤i → Pivot S i → p i=false) :
    ∃ q, Below N q ∧ Allowed Q q ∧ Reduced S q ∧ S.mem (add p q) := by
  induction k generalizing p with
  | zero =>
    exact ⟨p,pk,allowed,fun i hi => high i (Nat.zero_le _) hi,by rw [add_self]; exact S.zero_mem⟩
  | succ k ih =>
    by_cases active : p k=true ∧ Pivot S k
    · obtain ⟨v,vm,vl,vb,va⟩ := closed k (allowed k active.1) active.2
      let u := add p v
      have ub : Below N u := below_add pk (below_mono vb kn)
      have ua : Allowed Q u := allowed_add allowed va
      have uh : ∀ i, k≤i → Pivot S i → u i=false := by
        intro i hi piv
        by_cases eq : i=k
        · subst i
          simp [u,add,active.1,vl]
        · simp [u,add,high i (by omega) piv,vb i (by omega)]
      obtain ⟨q,qb,qa,qr,qm⟩ := ih (by omega) ub ua uh
      refine ⟨q,qb,qa,qr,?_⟩
      have z := S.add_mem vm qm
      change S.mem (add v (add (add p v) q)) at z
      rw [add_comm p v,add_assoc,cancel] at z
      exact z
    · have ph : ∀ i, k≤i → Pivot S i → p i=false := by
        intro i hi piv
        by_cases eq : i=k
        · subst i
          cases b : p k
          · rfl
          · exact False.elim (active ⟨b,piv⟩)
        · exact high i (by omega) piv
      exact ih (by omega) pk allowed ph

theorem normal_allowed {S : Space} {Q : Nat → Prop} {k : Nat} {p : Vector}
    (closed : PivotClosed S Q) (pk : Below k p) (allowed : Allowed Q p) :
    Allowed Q (normal S k p) := by
  obtain ⟨q,qb,qa,qr,qm⟩ := exists_allowed_remainder closed k k (Nat.le_refl _) pk allowed
    (fun i hi _ => pk i hi)
  rw [normal_unique pk qb qr qm]
  exact qa

theorem normal_congr {S : Space} {k : Nat} {p q : Vector}
    (pk : Below k p) (qk : Below k q) (eq : S.mem (add p q)) :
    normal S k p=normal S k q := by
  have z := (normal_kernel (below_add pk qk)).mpr eq
  rw [normal_linear pk qk] at z
  exact eq_of_add_zero z

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure.Triangular
