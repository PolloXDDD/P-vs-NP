import PvsNP.AffineDensityWitness

/-! The pair certificate detects exactly the case of covering
multiplicity at most two, not just a syntactic sufficient test. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open ParityProjection (words)

def multiplicity (es : Events) (a : Bits) : Nat :=
  (es.filter fun s => systemTest s.basis a).length

theorem multiplicity_cons (s : Space) (es : Events) (a : Bits) :
    multiplicity (s::es) a=(if systemTest s.basis a then 1 else 0)+multiplicity es a := by
  unfold multiplicity
  cases e : systemTest s.basis a <;> simp [e] <;> omega

theorem multiplicity_zero (es : Events) (a : Bits) :
    multiplicity es a=0 ↔ hit es a=false := by
  induction es with
  | nil => simp [multiplicity,hit]
  | cons s es ih =>
    rw [multiplicity_cons]
    change (if systemTest s.basis a then 1 else 0)+multiplicity es a=0 ↔
      (systemTest s.basis a || hit es a)=false
    cases e : systemTest s.basis a <;> simp [ih]

theorem card_zero_iff {n : Nat} {f : Bits → Bool} :
    card n f=0 ↔ ∀ a : Bits,a.length=n → f a=false := by
  unfold card
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  constructor
  · intro h a len
    apply Bool.eq_false_iff.mpr
    apply h
    rw [←len]
    exact InterfaceTable.mem_words a
  · intro h a ha
    rw [h a (ParityProjection.word_length ha)]
    decide

theorem max_zero_exact {n : Nat} {s : Space} {es : Events}
    (hs : s.Valid n) (he : Valid n es) :
    maxOverlap n s es=0 ↔
      ∀ a : Bits,a.length=n → systemTest s.basis a=true → hit es a=false := by
  constructor
  · intro h a len yes
    have e := card_zero_iff.mp (max_overlap_zero hs he h) a len
    simpa [yes] using e
  · intro h
    have zero : card n (fun a => systemTest s.basis a && hit es a)=0 := by
      apply card_zero_iff.mpr
      intro a len
      cases e : systemTest s.basis a
      · rfl
      · simp [h a len e]
    have le := max_overlap_le hs he
    omega

theorem disjoint_iff_multiplicity {n : Nat} {es : Events} (he : Valid n es) :
    disjointList n es=true ↔ ∀ a : Bits,a.length=n → multiplicity es a≤1 := by
  induction es with
  | nil => simp [disjointList,multiplicity]
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    change (maxOverlap n s es==0 && disjointList n es)=true ↔ _
    rw [Bool.and_eq_true_iff,beq_iff_eq,max_zero_exact hs ht,ih ht]
    constructor
    · rintro ⟨no,tail⟩ a len
      rw [multiplicity_cons]
      cases h : systemTest s.basis a
      · simpa [h] using tail a len
      · have z := (multiplicity_zero es a).mpr (no a len h)
        simp [z]
    · intro h
      constructor
      · intro a len yes
        apply (multiplicity_zero es a).mp
        have q := h a len
        rw [multiplicity_cons,yes] at q
        simp only [ite_true] at q
        omega
      · intro a len
        have q := h a len
        rw [multiplicity_cons] at q
        omega

theorem restrict_multiplicity {n : Nat} {p : Space} {es : Events} {a : Bits}
    (hp : p.Valid n) (he : Valid n es) (len : a.length=n) :
    multiplicity (restrict n p es) a=
      if systemTest p.basis a then multiplicity es a else 0 := by
  induction es with
  | nil => simp [multiplicity,restrict]
  | cons s es ih =>
    have q := intersect_exact hp (relative_bounded (p:=p) (he s (by simp)).1) len
    rw [relative_exact] at q
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    unfold restrict
    rw [List.filterMap_cons]
    cases e : intersect n p (relativeRows p s.basis) with
    | none =>
      rw [e] at q
      change false=(systemTest p.basis a && systemTest s.basis a) at q
      change multiplicity (restrict n p es) a=
        if systemTest p.basis a then multiplicity (s::es) a else 0
      rw [ih ht,multiplicity_cons]
      cases ep : systemTest p.basis a <;> cases es' : systemTest s.basis a <;>
        simp [ep,es'] at q ⊢
    | some t =>
      rw [e] at q
      change systemTest t.basis a=(systemTest p.basis a && systemTest s.basis a) at q
      change multiplicity (t::restrict n p es) a=
        if systemTest p.basis a then multiplicity (s::es) a else 0
      rw [multiplicity_cons,multiplicity_cons,q,ih ht]
      cases systemTest p.basis a <;> cases systemTest s.basis a <;> rfl

theorem no_triples_iff_multiplicity {n : Nat} {es : Events} (he : Valid n es) :
    noTriples n es=true ↔ ∀ a : Bits,a.length=n → multiplicity es a≤2 := by
  induction es with
  | nil => simp [noTriples,multiplicity]
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    change (disjointList n (restrict n s es) && noTriples n es)=true ↔ _
    rw [Bool.and_eq_true_iff,disjoint_iff_multiplicity (restrict_valid hs ht),ih ht]
    constructor
    · rintro ⟨dis,tail⟩ a len
      rw [multiplicity_cons]
      cases e : systemTest s.basis a
      · simpa [e] using tail a len
      · have q := dis a len
        rw [restrict_multiplicity hs ht len,e] at q
        simp only [ite_true] at q ⊢
        omega
    · intro h
      constructor
      · intro a len
        rw [restrict_multiplicity hs ht len]
        have q := h a len
        rw [multiplicity_cons] at q
        cases e : systemTest s.basis a <;> simp [e] at q ⊢ <;> omega
      · intro a len
        have q := h a len
        rw [multiplicity_cons] at q
        omega

end PvsNP.CNF.Affine.Union
