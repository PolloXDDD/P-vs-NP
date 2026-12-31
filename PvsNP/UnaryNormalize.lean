import PvsNP.UnaryRange

/-! Extract scalar factors before pooling weighted unary products.
Extended Euclid avoids scanning the modulus. If neither component is a
unit, exact integer gcd extraction remains valid, even for zero divisors. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight.Projective
open BooleanPolynomial (Congruent congr_mul congr_add)

/-- Coefficients of the extended Euclidean algorithm, on natural inputs. -/
def bezout (a b : Nat) : Int × Int :=
  if _h : a=0 then (0,1) else
    let (s,t) := bezout (b%a) a
    (t-s*Int.ofNat (b/a),s)
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

theorem bezout_exact (a b : Nat) :
    (bezout a b).1*Int.ofNat a+(bezout a b).2*Int.ofNat b=Int.ofNat (a.gcd b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    rw [bezout]
    split
    next h => subst a; simp
    next h =>
      cases e : bezout (b%a) a with
      | mk s t =>
        have hr := ih (b%a) (Nat.mod_lt _ (Nat.pos_of_ne_zero h)) a
        rw [e] at hr
        have div := congrArg Int.ofNat (Nat.mod_add_div b a)
        change (↑(b%a+a*(b/a)) : Int) = ↑b at div
        rw [Int.natCast_add,Int.natCast_mul] at div
        rw [Nat.gcd_rec a b,←hr]
        change (t-s*↑(b/a))*(↑a : Int)+s*↑b=s*↑(b%a)+t*↑a
        rw [Int.sub_mul,←div,Int.mul_add]
        have eq : s*↑(b/a)*↑a=s*(↑a*↑(b/a)) := by ac_rfl
        rw [eq]
        omega

def inverse (p u : Int) : Option Int :=
  if (p.toNat).gcd (u%p).toNat=1 then
    some ((bezout (u%p).toNat p.toNat).1%p)
  else none

theorem inverse_sound {p u q : Int} (hp : 1<p) (h : inverse p u=some q) :
    Congruent p (q*u) 1 := by
  unfold inverse at h
  split at h
  next g =>
    have e := Option.some.inj h
    subst q
    have z := bezout_exact (u%p).toNat p.toNat
    rw [Nat.gcd_comm,g] at z
    change _ * (↑(u%p).toNat : Int) + _ * (↑p.toNat : Int) = 1 at z
    rw [Int.toNat_of_nonneg (Int.emod_nonneg u (by omega : p≠0)),
      Int.toNat_of_nonneg (by omega : 0≤p)] at z
    have r := congrArg (fun i : Int => i%p) z
    simp only [Int.add_mul_emod_self_right] at r
    unfold Congruent
    rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod]
    exact (Int.mul_emod _ _ _).trans (by simpa only [Int.mul_emod,Int.emod_emod] using r)
  next => contradiction

def unitScale (p u q : Int) (w : Weight) : Weight × Int :=
  (⟨w.index,(q*w.lo)%p,(q*w.hi)%p⟩,u%p)

theorem unit_scale_exact (p u q : Int) (w : Weight) (a : Assignment)
    (h : Congruent p (q*u) 1) :
    Congruent p ((unitScale p u q w).2*(unitScale p u q w).1.value a) (w.value a) := by
  have re : ∀ v : Int, Congruent p ((u%p)*((q*v)%p)) v := by
    intro v
    have h1 := congr_mul (Int.emod_emod u p) (Int.emod_emod (q*v) p)
    have h2 := congr_mul h (show Congruent p v v from rfl)
    have eq : u*(q*v)=(q*u)*v := by ac_rfl
    rw [eq] at h1
    exact h1.trans (by simpa only [Int.one_mul,Congruent] using h2)
  unfold unitScale Weight.value Weight.atBit
  cases a w.index <;> exact re _

def gcdScale (w : Weight) : Weight × Int :=
  let g : Int := Int.ofNat (w.lo.gcd w.hi)
  if g=0 then (w,1) else (⟨w.index,w.lo/g,w.hi/g⟩,g)

theorem gcd_scale_exact (w : Weight) (a : Assignment) :
    (gcdScale w).2*(gcdScale w).1.value a=w.value a := by
  unfold gcdScale
  dsimp only
  split
  · simp
  · change ↑(w.lo.gcd w.hi)*(if a w.index then w.hi/↑(w.lo.gcd w.hi) else w.lo/↑(w.lo.gcd w.hi))=w.value a
    unfold Weight.value Weight.atBit
    cases a w.index
    · simp only [Bool.false_eq_true,ite_false,Int.mul_comm (↑(w.lo.gcd w.hi))]
      exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
    · simp only [ite_true,Int.mul_comm (↑(w.lo.gcd w.hi))]
      exact Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)

def normalizeWeight (p : Int) (w : Weight) : Weight × Int :=
  if 1<p then
    match inverse p w.lo with
    | some q => unitScale p w.lo q w
    | none => match inverse p w.hi with
      | some q => unitScale p w.hi q w
      | none => gcdScale (reduced p w)
  else gcdScale w

theorem normalize_weight_exact (p : Int) (w : Weight) (a : Assignment) :
    Congruent p ((normalizeWeight p w).2*(normalizeWeight p w).1.value a) (w.value a) := by
  unfold normalizeWeight
  split
  next hp =>
    cases e : inverse p w.lo with
    | some q => exact unit_scale_exact p _ q w a (inverse_sound hp e)
    | none =>
      cases e' : inverse p w.hi with
      | some q => exact unit_scale_exact p _ q w a (inverse_sound hp e')
      | none =>
        simp only [gcd_scale_exact]
        exact reduced_value p w a
  next => rw [gcd_scale_exact]; rfl

def normalizeKey (p : Int) : Key → Key × Int
  | [] => ([],1%p)
  | w::ws =>
    let (v,u) := normalizeWeight p w
    let (tail,c) := normalizeKey p ws
    (v::tail,(u*c)%p)

theorem normalize_key_exact (p : Int) (s : Key) (a : Assignment) :
    Congruent p ((normalizeKey p s).2*product (normalizeKey p s).1 a) (product s a) := by
  induction s with
  | nil => simp [normalizeKey,product,Congruent]
  | cons w ws ih =>
    cases h : normalizeWeight p w with
    | mk v u =>
      cases e : normalizeKey p ws with
      | mk tail c =>
        have wv := normalize_weight_exact p w a
        rw [h] at wv
        rw [e] at ih
        simp only [normalizeKey,h,e,product] at *
        have c1 := congr_mul (Int.emod_emod (u*c) p)
          (show Congruent p (v.value a*product tail a) (v.value a*product tail a) from rfl)
        have eq : u*c*(v.value a*product tail a)=(u*v.value a)*(c*product tail a) := by ac_rfl
        rw [eq] at c1
        exact c1.trans (congr_mul wv ih)

def normalizeTerm (p : Int) (t : Term) : Term :=
  let (s,c) := normalizeKey p t.1
  (clean s,(t.2*c)%p)

theorem normalize_term_exact (p : Int) (t : Term) (a : Assignment) :
    Congruent p (termValue (normalizeTerm p t) a) (termValue t a) := by
  simp only [normalizeTerm,termValue,clean_value]
  have h := congr_mul (Int.emod_emod (t.2*(normalizeKey p t.1).2) p)
    (show Congruent p (product (normalizeKey p t.1).1 a) (product (normalizeKey p t.1).1 a) from rfl)
  rw [Int.mul_assoc] at h
  exact h.trans (congr_mul (show Congruent p t.2 t.2 from rfl) (normalize_key_exact p t.1 a))

theorem normalize_sum_exact (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (s.map (normalizeTerm p)) a) (value s a) := by
  induction s with
  | nil => rfl
  | cons t ts ih => exact congr_add (normalize_term_exact p t a) ih

/-- A unit witness forces the gcd test to succeed. -/
theorem inverse_complete {p u q : Int} (hp : 1<p) (h : Congruent p (q*u) 1) :
    ∃ r, inverse p u=some r := by
  let d := p.toNat.gcd (u%p).toNat
  have dp : (↑d : Int) ∣ p := by
    have e := Nat.gcd_dvd_left p.toNat (u%p).toNat
    obtain ⟨k,hk⟩ := e
    refine ⟨↑k, ?_⟩
    have e := congrArg Int.ofNat hk
    change (↑p.toNat : Int)=↑(d*k) at e
    rwa [Int.toNat_of_nonneg (by omega : 0≤p),Int.natCast_mul] at e
  have du : (↑d : Int) ∣ u%p := by
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_right p.toNat (u%p).toNat
    refine ⟨↑k, ?_⟩
    have e := congrArg Int.ofNat hk
    change (↑(u%p).toNat : Int)=↑(d*k) at e
    rwa [Int.toNat_of_nonneg (Int.emod_nonneg u (by omega : p≠0)),Int.natCast_mul] at e
  have du' : (↑d : Int) ∣ u := by
    rw [←Int.emod_add_mul_ediv u p]
    exact Int.dvd_add du (Int.dvd_mul_of_dvd_left dp)
  have dqu : (↑d : Int) ∣ q*u := by rw [Int.mul_comm]; exact Int.dvd_mul_of_dvd_left du'
  have pd : p ∣ q*u-1 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  have d1 := Int.dvd_sub dqu (Int.dvd_trans dp pd)
  have d1' : (↑d : Int) ∣ 1 := by rwa [show q*u-(q*u-1)=1 by omega] at d1
  have eq : (↑d : Int)=1 := Int.dvd_antisymm (by omega) (by omega) d1' (by simp)
  have g : p.toNat.gcd (u%p).toNat=1 := by omega
  exact ⟨(bezout (u%p).toNat p.toNat).1%p,by simp [inverse,g]⟩

/-- Equal cross products at a shared unit pivot give equal normalized
other components. This uses no field assumption. -/
theorem normalized_cross {p u v q r a b : Int}
    (hu : Congruent p (q*u) 1) (hv : Congruent p (r*v) 1)
    (cross : Congruent p (v*a) (u*b)) :
    Congruent p (q*a) (r*b) := by
  have c := congr_mul (show Congruent p (q*r) (q*r) from rfl) cross
  have e1 : q*r*(v*a)=(r*v)*(q*a) := by ac_rfl
  have e2 : q*r*(u*b)=(q*u)*(r*b) := by ac_rfl
  rw [e1,e2] at c
  have l := congr_mul hv (show Congruent p (q*a) (q*a) from rfl)
  have rr := congr_mul hu (show Congruent p (r*b) (r*b) from rfl)
  rw [Int.one_mul] at l rr
  exact l.symm.trans (c.trans rr)

/-- Two unit-proportional pairs normalize identically when both have
a unit in the false branch (the first pivot selected). -/
theorem normalize_shared_lo {p : Int} (hp : 1<p) {w v : Weight}
    (idx : w.index=v.index) {q r : Int}
    (h : inverse p w.lo=some q) (h' : inverse p v.lo=some r)
    (cross : Congruent p (v.lo*w.hi) (w.lo*v.hi)) :
    (normalizeWeight p w).1=(normalizeWeight p v).1 := by
  simp only [normalizeWeight,hp,ite_true,h,h',unitScale]
  have l := inverse_sound hp h
  have l' := inverse_sound hp h'
  have other := normalized_cross l l' cross
  simp only [Congruent] at l l' other
  rw [idx,l,l',other]

theorem normalize_shared_hi {p : Int} (hp : 1<p) {w v : Weight}
    (idx : w.index=v.index)
    (n : inverse p w.lo=none) (n' : inverse p v.lo=none)
    {q r : Int} (h : inverse p w.hi=some q) (h' : inverse p v.hi=some r)
    (cross : Congruent p (v.hi*w.lo) (w.hi*v.lo)) :
    (normalizeWeight p w).1=(normalizeWeight p v).1 := by
  simp only [normalizeWeight,hp,ite_true,n,n',h,h',unitScale]
  have l := inverse_sound hp h
  have l' := inverse_sound hp h'
  have other := normalized_cross l l' cross
  simp only [Congruent] at l l' other
  rw [idx,l,l',other]

/-- Multiplication by a unit preserves availability of a unit pivot. -/
theorem scaled_unit_iff {p a b k z : Int} (hp : 1<p)
    (hk : Congruent p (z*k) 1) (scale : Congruent p b (k*a)) :
    (inverse p a).isSome=(inverse p b).isSome := by
  have forth : ∀ q, inverse p a=some q → ∃ r, inverse p b=some r := by
    intro q hq
    have ha := inverse_sound hp hq
    apply inverse_complete (q:=q*z) hp
    have h := congr_mul (show Congruent p (q*z) (q*z) from rfl) scale
    have e : q*z*(k*a)=(q*a)*(z*k) := by ac_rfl
    rw [e] at h
    exact h.trans (by simpa only [Int.one_mul,Congruent] using congr_mul ha hk)
  have back : ∀ q, inverse p b=some q → ∃ r, inverse p a=some r := by
    intro q hq
    have hb := inverse_sound hp hq
    apply inverse_complete (q:=q*k) hp
    have h := congr_mul (show Congruent p q q from rfl) scale
    rw [←Int.mul_assoc] at h
    exact h.symm.trans hb
  cases ea : inverse p a <;> cases eb : inverse p b <;> simp
  · next r => obtain ⟨s,hs⟩ := back r eb; rw [ea] at hs; contradiction
  · next r => obtain ⟨s,hs⟩ := forth r ea; rw [eb] at hs; contradiction

/-- The normalized direction is invariant under unit scaling whenever
one of the two components is a unit. The ring can be composite. -/
theorem normalize_unit_proportional {p k z : Int} (hp : 1<p)
    {w v : Weight} (idx : w.index=v.index)
    (hk : Congruent p (z*k) 1)
    (lo : Congruent p v.lo (k*w.lo)) (hi : Congruent p v.hi (k*w.hi))
    (unit : (inverse p w.lo).isSome=true ∨ (inverse p w.hi).isSome=true) :
    (normalizeWeight p w).1=(normalizeWeight p v).1 := by
  have cross : Congruent p (v.lo*w.hi) (w.lo*v.hi) := by
    have h := congr_mul lo (show Congruent p w.hi w.hi from rfl)
    have g := congr_mul (show Congruent p w.lo w.lo from rfl) hi
    have e : k*w.lo*w.hi=w.lo*(k*w.hi) := by ac_rfl
    rw [e] at h
    exact h.trans g.symm
  have l := scaled_unit_iff hp hk lo
  have h := scaled_unit_iff hp hk hi
  cases e : inverse p w.lo <;> cases e' : inverse p v.lo
  · rw [e] at unit
    simp at unit
    cases f : inverse p w.hi <;> cases f' : inverse p v.hi
    · simp [f] at unit
    · simp [f] at unit
    · simp [f,f'] at h
    · next q r =>
      apply normalize_shared_hi hp idx e e' f f'
      simpa only [Int.mul_comm,Congruent] using cross.symm
  · simp [e,e'] at l
  · simp [e,e'] at l
  · next q r => exact normalize_shared_lo hp idx e e' cross

end PvsNP.CNF.UnaryWeight.Projective
