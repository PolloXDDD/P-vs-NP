import PvsNP.AffineTripleMerge

/-! Search all triples of indexed events and contract a certified
cover. Every successful contraction deletes two events and preserves
the exact pointwise union. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Triple

def pullThird (n : Nat) (s t : Space) : Events → Option (Space × Events)
  | [] => none
  | u::us => match merge n s t u with
    | some p => some (p,us)
    | none => (pullThird n s t us).map fun (p,rest) => (p,u::rest)

theorem third_info {n : Nat} {s t p : Space} {es rest : Events}
    (hs : s.Valid n) (ht : t.Valid n) (he : Valid n es)
    (e : pullThird n s t es=some (p,rest)) :
    p.Valid n ∧ Valid n rest ∧ rest.length+1=es.length ∧
    ∀ a : Bits,a.length=n →
      hit (p::rest) a=hit (s::t::es) a := by
  induction es generalizing p rest with
  | nil => contradiction
  | cons u us ih =>
    have hu := he u (by simp)
    have hv : Valid n us := fun v hv => he v (by simp [hv])
    unfold pullThird at e
    cases em : merge n s t u with
    | some q =>
      simp only [em,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨hp,hx⟩ := merge_info hs ht hu em
      refine ⟨hp,hv,rfl,?_⟩
      intro a len
      have eq := hx a len
      simp only [hit,List.any_cons,List.any_nil,Bool.or_false] at eq
      change (systemTest q.basis a || hit us a)=
        (systemTest s.basis a || (systemTest t.basis a || (systemTest u.basis a || hit us a)))
      rw [eq]
      simp only [Bool.or_assoc]
    | none =>
      cases er : pullThird n s t us with
      | none => simp [em,er] at e
      | some z =>
        obtain ⟨q,r⟩ := z
        simp only [em,er,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨hq,hr,hlen,hx⟩ := ih hv er
        refine ⟨hq,?_,by simp; omega,?_⟩
        · intro v hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hu
          · exact hr v hm
        · intro a len
          have eq := hx a len
          change (systemTest q.basis a || hit r a)=
            (systemTest s.basis a || (systemTest t.basis a || hit us a)) at eq
          change (systemTest q.basis a || (systemTest u.basis a || hit r a))=
            (systemTest s.basis a || (systemTest t.basis a || (systemTest u.basis a || hit us a)))
          rw [←Bool.or_left_comm,eq]
          rw [Bool.or_left_comm (systemTest u.basis a), ←Bool.or_assoc (systemTest t.basis a)]
          simp only [Bool.or_assoc,Bool.or_left_comm (systemTest u.basis a)]

def pullSecond (n : Nat) (s : Space) : Events → Option (Space × Events)
  | [] => none
  | t::ts => match pullThird n s t ts with
    | some z => some z
    | none => (pullSecond n s ts).map fun (p,rest) => (p,t::rest)

theorem second_info {n : Nat} {s p : Space} {es rest : Events}
    (hs : s.Valid n) (he : Valid n es)
    (e : pullSecond n s es=some (p,rest)) :
    p.Valid n ∧ Valid n rest ∧ rest.length+2=es.length ∧
    ∀ a : Bits,a.length=n → hit (p::rest) a=hit (s::es) a := by
  induction es generalizing p rest with
  | nil => contradiction
  | cons t ts ih =>
    have ht := he t (by simp)
    have hv : Valid n ts := fun v hv => he v (by simp [hv])
    unfold pullSecond at e
    cases em : pullThird n s t ts with
    | some q =>
      simp only [em,Option.some.injEq] at e
      subst q
      obtain ⟨hp,hr,len,hx⟩ := third_info hs ht hv em
      exact ⟨hp,hr,by simp; omega,hx⟩
    | none =>
      cases er : pullSecond n s ts with
      | none => simp [em,er] at e
      | some z =>
        obtain ⟨q,r⟩ := z
        simp only [em,er,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨hq,hr,len,hx⟩ := ih hv er
        refine ⟨hq,?_,by simp; omega,?_⟩
        · intro v hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ht
          · exact hr v hm
        · intro a len
          have eq := hx a len
          change (systemTest q.basis a || hit r a)=(systemTest s.basis a || hit ts a) at eq
          change (systemTest q.basis a || (systemTest t.basis a || hit r a))=
            (systemTest s.basis a || (systemTest t.basis a || hit ts a))
          rw [←Bool.or_left_comm,eq,Bool.or_left_comm]

def once (n : Nat) : Events → Option Events
  | [] => none
  | s::es => match pullSecond n s es with
    | some (p,rest) => some (p::rest)
    | none => (once n es).map (s::·)

theorem once_info {n : Nat} {es out : Events} (he : Valid n es)
    (e : once n es=some out) :
    Valid n out ∧ out.length+2=es.length ∧
    ∀ a : Bits,a.length=n → hit out a=hit es a := by
  induction es generalizing out with
  | nil => contradiction
  | cons s es ih =>
    have hs := he s (by simp)
    have hv : Valid n es := fun v hv => he v (by simp [hv])
    unfold once at e
    cases em : pullSecond n s es with
    | some z =>
      obtain ⟨p,rest⟩ := z
      simp only [em,Option.some.injEq] at e
      subst out
      obtain ⟨hp,hr,len,hx⟩ := second_info hs hv em
      refine ⟨?_,by simp; omega,hx⟩
      intro v hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hp
      · exact hr v hm
    | none =>
      cases er : once n es with
      | none => simp [em,er] at e
      | some rest =>
        simp only [em,er,Option.map_some,Option.some.injEq] at e
        subst out
        obtain ⟨hr,len,hx⟩ := ih hv er
        refine ⟨?_,by simp; omega,?_⟩
        · intro v hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hs
          · exact hr v hm
        · intro a len
          change (systemTest s.basis a || hit rest a)=(systemTest s.basis a || hit es a)
          rw [hx a len]

/-- Pair contraction retains its original priority. Triple coverage
is attempted only at a pair fixed point. -/
def step (n : Nat) (es : Events) : Option Events :=
  match Union.once n es with
  | some out => some out
  | none => once n es

theorem step_info {n : Nat} {es out : Events} (he : Valid n es)
    (e : step n es=some out) :
    Valid n out ∧ out.length<es.length ∧
    ∀ a : Bits,a.length=n → hit out a=hit es a := by
  unfold step at e
  cases ep : Union.once n es with
  | some q =>
    simp only [ep,Option.some.injEq] at e
    subst q
    obtain ⟨hv,len,hx⟩ := Union.once_info he ep
    exact ⟨hv,by omega,hx⟩
  | none =>
    rw [ep] at e
    obtain ⟨hv,len,hx⟩ := once_info he e
    exact ⟨hv,by omega,hx⟩

def loop (n : Nat) : Nat → Events → Events
  | 0,es => es
  | fuel+1,es => match step n es with
    | none => es
    | some out => loop n fuel out

theorem loop_info {n : Nat} (fuel : Nat) {es : Events} (he : Valid n es) :
    Valid n (loop n fuel es) ∧ (loop n fuel es).length≤es.length ∧
    (es.length≤fuel → step n (loop n fuel es)=none) ∧
    ∀ a : Bits,a.length=n → hit (loop n fuel es) a=hit es a := by
  induction fuel generalizing es with
  | zero =>
    refine ⟨he,Nat.le_refl _,?_,fun _ _ => rfl⟩
    intro h
    have z : es=[] := List.length_eq_zero_iff.mp (by omega)
    subst es
    rfl
  | succ fuel ih =>
    unfold loop
    split
    next e => exact ⟨he,Nat.le_refl _,fun _ => e,fun _ _ => rfl⟩
    next out e =>
      obtain ⟨hv,len,hx⟩ := step_info he e
      obtain ⟨h1,h2,h3,h4⟩ := ih hv
      exact ⟨h1,by omega,fun h => h3 (by omega),fun a len => (h4 a len).trans (hx a len)⟩

def compress (n : Nat) (es : Events) := loop n es.length es

theorem compress_info {n : Nat} {es : Events} (he : Valid n es) :
    Valid n (compress n es) ∧ (compress n es).length≤es.length ∧
    step n (compress n es)=none ∧
    ∀ a : Bits,a.length=n → hit (compress n es) a=hit es a := by
  obtain ⟨h1,h2,h3,h4⟩ := loop_info es.length he
  exact ⟨h1,h2,h3 (Nat.le_refl _),h4⟩

end PvsNP.CNF.Affine.Union.Triple
