import PvsNP.AffineLevels

/-! Finite alternating binomial sums, with a signed correction
term rather than an appeal to an external inclusion-exclusion axiom. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union

def sign (k : Nat) : Int := if k%2=0 then 1 else -1

theorem sign_succ (k : Nat) : sign (k+1) = -sign k := by
  unfold sign
  by_cases e : k%2=0
  · have h : (k+1)%2≠0 := by omega
    simp [e,h]
  · have h : (k+1)%2=0 := by omega
    simp [e,h]

def alt (t : Nat) : Nat → Int
  | 0 => 0
  | k+1 => alt t k+sign k*Int.ofNat (binom t (k+1))

theorem alt_zero (k : Nat) : alt 0 k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [alt,ih,binom]

/-- Sum from i=1 to k of (-1)^(i+1) C(t+1,i). -/
theorem alt_formula (t k : Nat) :
    alt (t+1) k=1-sign k*Int.ofNat (binom t k) := by
  induction k with
  | zero => simp [alt,sign,binom]
  | succ k ih =>
    rw [alt,ih,sign_succ,binom]
    change 1-sign k*(↑(binom t k):Int)+sign k*↑(binom t k+binom t (k+1))=
      1-(-sign k)*↑(binom t (k+1))
    rw [Int.natCast_add,Int.mul_add,Int.neg_mul]
    omega

theorem alt_exact {t k : Nat} (h : t≤k) :
    alt t k=if t=0 then 0 else 1 := by
  cases t with
  | zero => simp [alt_zero]
  | succ t =>
    rw [alt_formula,binom_zero (by omega : t<k)]
    simp

theorem alt_upper (t k : Nat) (odd : k%2=1) :
    (if t=0 then 0 else 1 : Int)≤alt t k := by
  cases t with
  | zero => simp [alt_zero]
  | succ t =>
    rw [alt_formula]
    have ne : k%2≠0 := by omega
    simp [sign,ne]
    omega

theorem alt_lower (t k : Nat) (even : k%2=0) :
    alt t k≤(if t=0 then 0 else 1 : Int) := by
  cases t with
  | zero => simp [alt_zero]
  | succ t =>
    rw [alt_formula]
    simp [sign,even]
    omega

/-- An odd-order partial sum overestimates a nonempty union;
an even-order partial sum underestimates it. The full error for
a word in at least one event is a single binomial coefficient. -/
def signedLevels (n : Nat) (es : Events) : Nat → Events × Events
  | 0 => ([],[])
  | k+1 =>
    let p := signedLevels n es k
    if k%2=0 then (p.1++level n es k,p.2)
    else (p.1,p.2++level n es k)

theorem signed_levels_valid {n : Nat} {es : Events} (he : Valid n es) (k : Nat) :
    Valid n (signedLevels n es k).1 ∧ Valid n (signedLevels n es k).2 := by
  induction k with
  | zero => exact ⟨by simp [Valid,signedLevels],by simp [Valid,signedLevels]⟩
  | succ k ih =>
    rw [signedLevels]
    split
    · refine ⟨?_,ih.2⟩
      intro t ht
      rcases List.mem_append.mp ht with hm | hm
      · exact ih.1 t hm
      · exact level_valid he k t hm
    · refine ⟨ih.1,?_⟩
      intro t ht
      rcases List.mem_append.mp ht with hm | hm
      · exact ih.2 t hm
      · exact level_valid he k t hm

theorem signed_levels_value {n : Nat} {es : Events} (he : Valid n es)
    (k : Nat) (a : Bits) (len : a.length=n) :
    Int.ofNat (multiplicity (signedLevels n es k).1 a)-
      Int.ofNat (multiplicity (signedLevels n es k).2 a)=alt (multiplicity es a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [signedLevels,alt]
    change (↑(multiplicity (signedLevels n es k).1 a):Int)-↑(multiplicity (signedLevels n es k).2 a)=alt (multiplicity es a) k at ih
    split
    next eq =>
      rw [multiplicity_append,level_multiplicity he a len k,sign]
      simp only [eq,ite_true,Int.one_mul]
      change (↑(multiplicity (signedLevels n es k).1 a+binom (multiplicity es a) (k+1)):Int)-
        ↑(multiplicity (signedLevels n es k).2 a)=alt (multiplicity es a) k+↑(binom (multiplicity es a) (k+1))
      rw [Int.natCast_add]
      omega
    next ne =>
      rw [multiplicity_append,level_multiplicity he a len k,sign]
      simp only [ne,ite_false,Int.neg_one_mul]
      change (↑(multiplicity (signedLevels n es k).1 a):Int)-
        ↑(multiplicity (signedLevels n es k).2 a+binom (multiplicity es a) (k+1))=
        alt (multiplicity es a) k-↑(binom (multiplicity es a) (k+1))
      rw [Int.natCast_add]
      omega

theorem hit_append (es cs : Events) (a : Bits) :
    hit (es++cs) a=(hit es a || hit cs a) := by
  simp [hit,List.any_append]

theorem signed_hit_imp {n : Nat} {es : Events} (he : Valid n es)
    {a : Bits} (len : a.length=n) (k : Nat)
    (yes : hit (signedLevels n es k).1 a=true) : hit es a=true := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [signedLevels] at yes
    split at yes
    · rw [hit_append] at yes
      rcases Bool.or_eq_true_iff.mp yes with yes | yes
      · exact ih yes
      · exact level_hit he len yes
    · exact ih yes

theorem signed_hit_back (n : Nat) (es : Events) (a : Bits)
    {k : Nat} (pos : 0<k) (yes : hit es a=true) :
    hit (signedLevels n es k).1 a=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [signedLevels,level_one,hit_append,hit] using yes
    | succ k =>
      rw [signedLevels]
      split
      · rw [hit_append]
        exact Bool.or_eq_true_iff.mpr (.inl (ih (by omega)))
      · exact ih (by omega)

theorem signed_hit_exact {n : Nat} {es : Events} (he : Valid n es)
    {a : Bits} (len : a.length=n) {k : Nat} (pos : 0<k) :
    hit (signedLevels n es k).1 a=hit es a := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨signed_hit_imp he len k,signed_hit_back n es a pos⟩

theorem hit_indicator (es : Events) (a : Bits) :
    (if multiplicity es a=0 then 0 else 1 : Int)=
      (if hit es a then 1 else 0 : Int) := by
  cases e : hit es a
  · have z := (multiplicity_zero es a).mpr e
    simp [z]
  · have ne : multiplicity es a≠0 := fun z => by
      have bad := (multiplicity_zero es a).mp z
      rw [e] at bad
      contradiction
    simp [ne]

theorem signed_upper_dominates {n : Nat} {es : Events} (he : Valid n es)
    {k : Nat} (odd : k%2=1) :
    Dominates n (signedLevels n es k).1 (signedLevels n es k).2 := by
  intro a len
  have p : 0<k := by omega
  have h := alt_upper (multiplicity es a) k odd
  rw [hit_indicator es a,←signed_levels_value he k a len,
    ←signed_hit_exact he len p] at h
  cases eh : hit (signedLevels n es k).1 a <;> simp [eh] at h ⊢ <;> omega

theorem signed_exact_dominates {n : Nat} {es : Events} (he : Valid n es)
    {k : Nat} (pos : 0<k) (empty : level n es k=[]) :
    Dominates n (signedLevels n es k).1 (signedLevels n es k).2 := by
  intro a len
  have m := (level_empty_iff he k).mp empty a len
  have e := alt_exact m
  rw [hit_indicator es a,←signed_levels_value he k a len,
    ←signed_hit_exact he len pos] at e
  cases eh : hit (signedLevels n es k).1 a <;> simp [eh] at e ⊢ <;> omega

end PvsNP.CNF.Affine.Union
