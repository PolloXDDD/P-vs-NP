import PvsNP.AffinePairWitness

/-! Distinct list positions, rather than distinct canonical spaces,
index the intersection levels. Equal spaces retain their multiplicity.
Inconsistent intersections alone are discarded. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union

def binom : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => binom n k+binom n (k+1)

theorem binom_zero {n k : Nat} (h : n<k) : binom n k=0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [binom,ih (by omega : n<k),ih (by omega : n<k+1)]

theorem binom_positive {n k : Nat} (h : k≤n) : 0<binom n k := by
  induction n generalizing k with
  | zero =>
    have z : k=0 := by omega
    subst k
    decide
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      rw [binom]
      have pos := ih (by omega : k≤n)
      omega

theorem binom_one (n : Nat) : binom n 1=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom,binom,ih]; omega

theorem binom_zero_iff (n k : Nat) : binom n k=0 ↔ n<k := by
  constructor
  · intro z
    by_cases h : k≤n
    · have p := binom_positive h
      omega
    · omega
  · exact binom_zero

/-- Level k stores intersections of k+1 distinct positions. The
head-containing subfamily and the head-free subfamily are disjoint
as families of indices. -/
def level (n : Nat) : Events → Nat → Events
  | [],_ => []
  | s::es,0 => s::es
  | s::es,k+1 => restrict n s (level n es k)++level n es (k+1)

theorem level_one (n : Nat) (es : Events) : level n es 0=es := by
  cases es <;> rfl

theorem level_valid {n : Nat} {es : Events} (he : Valid n es) (k : Nat) :
    Valid n (level n es k) := by
  induction es generalizing k with
  | nil => exact he
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t hm => he t (by simp [hm])
    cases k with
    | zero => exact he
    | succ k =>
      intro t hm
      change t∈restrict n s (level n es k)++level n es (k+1) at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact restrict_valid hs (ih ht k) t hm
      · exact ih ht (k+1) t hm

theorem multiplicity_length (es : Events) (a : Bits) : multiplicity es a≤es.length :=
  List.length_filter_le _ _

theorem level_multiplicity {n : Nat} {es : Events} (he : Valid n es)
    (a : Bits) (len : a.length=n) (k : Nat) :
    multiplicity (level n es k) a=binom (multiplicity es a) (k+1) := by
  induction es generalizing k with
  | nil => cases k <;> rfl
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t hm => he t (by simp [hm])
    cases k with
    | zero =>
      rw [level_one,binom_one]
    | succ k =>
      change multiplicity (restrict n s (level n es k)++level n es (k+1)) a=_
      rw [multiplicity_append,restrict_multiplicity hs (level_valid ht k) len,
        ih ht k,ih ht (k+1),multiplicity_cons]
      cases h : systemTest s.basis a
      · simp
      · simp only [ite_true]
        rw [Nat.add_comm 1 (multiplicity es a),binom]

theorem level_length (n : Nat) (es : Events) (k : Nat) :
    (level n es k).length≤binom es.length (k+1) := by
  induction es generalizing k with
  | nil => cases k <;> exact Nat.zero_le _
  | cons s es ih =>
    cases k with
    | zero =>
      rw [level_one,binom_one]; exact Nat.le_refl _
    | succ k =>
      change (restrict n s (level n es k)++level n es (k+1)).length≤binom (es.length+1) (k+2)
      rw [List.length_append,binom]
      have le := restrict_length n s (level n es k)
      exact Nat.add_le_add (Nat.le_trans le (ih k)) (ih (k+1))

theorem level_empty_iff {n : Nat} {es : Events} (he : Valid n es) (k : Nat) :
    level n es k=[] ↔ ∀ a : Bits,a.length=n → multiplicity es a≤k := by
  constructor
  · intro e a len
    have q := level_multiplicity he a len k
    rw [e] at q
    have z : binom (multiplicity es a) (k+1)=0 := q.symm
    have lt := (binom_zero_iff _ _).mp z
    omega
  · intro h
    cases e : level n es k with
    | nil => rfl
    | cons t ts =>
      have hv := level_valid he k
      rw [e] at hv
      have ht := hv t (by simp)
      obtain ⟨a,len,m⟩ := valid_has_model ht
      have yes : systemTest t.basis a=true := (system_test_exact _ _).mpr m
      have q := level_multiplicity he a len k
      rw [e,multiplicity_cons,yes] at q
      have z := binom_zero (show multiplicity es a<k+1 by have le := h a len; omega)
      rw [z] at q
      simp at q

theorem level_hit {n : Nat} {es : Events} (he : Valid n es)
    {a : Bits} (len : a.length=n) {k : Nat} (h : hit (level n es k) a=true) :
    hit es a=true := by
  cases e : hit es a
  · have z := (multiplicity_zero es a).mpr e
    have q := level_multiplicity he a len k
    rw [z,binom] at q
    have bad := (multiplicity_zero (level n es k) a).mp q
    rw [h] at bad
    contradiction
  · rfl

end PvsNP.CNF.Affine.Union
