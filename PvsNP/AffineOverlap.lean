import PvsNP.AffineInferenceBounds

/-! Pairwise intersection arithmetic gives an improved union bound.
All intersection counts are computed by Gaussian elimination, never by
enumerating words. The finite word lists occur only in correctness proofs. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open ParityProjection (words)

def size (s : Option Space) : Nat :=
  match s with
  | none => 0
  | some t => 2^t.key.free

def card (n : Nat) (f : Bits → Bool) : Nat := ((words n).filter f).length

theorem card_congr {n : Nat} {f g : Bits → Bool}
    (e : ∀ a : Bits,a.length=n → f a=g a) : card n f=card n g := by
  unfold card
  congr 1
  exact List.filter_congr fun a ha => e a (ParityProjection.word_length ha)

theorem size_exact {n : Nat} {s : Option Space}
    (h : ∀ t,s=some t → t.Valid n) : size s=card n (Space.test s) := by
  cases s with
  | none => change 0=((words n).filter (fun _ => false)).length; rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  | some t => exact (models_length (h t rfl)).symm

theorem intersection_size {n : Nat} {s : Space} {rs : System}
    (hs : s.Valid n) (hr : Bounded n rs) :
    size (intersect n s rs)=card n (fun a => systemTest s.basis a && systemTest rs a) := by
  rw [size_exact (fun t e => intersect_valid hs hr e)]
  exact card_congr fun _ len => intersect_exact hs hr len

theorem card_le {n : Nat} {f g : Bits → Bool}
    (h : ∀ a : Bits,a.length=n → f a=true → g a=true) : card n f≤card n g := by
  have nd : ((words n).filter f).Nodup := (ParityProjection.words_nodup n).filter f
  apply nd.length_le_of_subset
  intro a ha
  obtain ⟨hw,hf⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨hw,h a (ParityProjection.word_length hw) hf⟩

theorem filter_union_card {α : Type} (xs : List α) (f g : α → Bool) :
    (xs.filter (fun a => f a || g a)).length+
      (xs.filter (fun a => f a && g a)).length=(xs.filter f).length+(xs.filter g).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases ef : f a <;> cases eg : g a <;> simp [ef,eg] <;> omega

theorem union_card (n : Nat) (f g : Bits → Bool) :
    card n (fun a => f a || g a)+card n (fun a => f a && g a)=card n f+card n g :=
  filter_union_card (words n) f g

def overlap (n : Nat) (s t : Space) : Nat :=
  size (intersect n s (relativeRows s t.basis))

theorem overlap_exact {n : Nat} {s t : Space} (hs : s.Valid n) (ht : t.Valid n) :
    overlap n s t=card n (fun a => systemTest s.basis a && systemTest t.basis a) := by
  rw [overlap,intersection_size hs (relative_bounded ht.1)]
  exact card_congr fun _ _ => relative_exact

def maxOverlap (n : Nat) (s : Space) : Events → Nat
  | [] => 0
  | t::es => max (overlap n s t) (maxOverlap n s es)

theorem max_overlap_le {n : Nat} {s : Space} {es : Events}
    (hs : s.Valid n) (he : Valid n es) :
    maxOverlap n s es≤card n (fun a => systemTest s.basis a && hit es a) := by
  induction es with
  | nil => simp [maxOverlap]
  | cons t es ih =>
    have ht := he t (by simp)
    have hv : Valid n es := fun u hu => he u (by simp [hu])
    rw [maxOverlap,overlap_exact hs ht]
    apply Nat.max_le.mpr
    constructor
    · apply card_le
      intro a _ h
      simpa [hit] using (show
        systemTest s.basis a=true ∧ (systemTest t.basis a=true ∨ hit es a=true) from
        ⟨(Bool.and_eq_true_iff.mp h).1,Or.inl (Bool.and_eq_true_iff.mp h).2⟩)
    · apply Nat.le_trans (ih hv)
      apply card_le
      intro a _ h
      simpa [hit] using (show
        systemTest s.basis a=true ∧ (systemTest t.basis a=true ∨ hit es a=true) from
        ⟨(Bool.and_eq_true_iff.mp h).1,Or.inr (Bool.and_eq_true_iff.mp h).2⟩)

theorem max_overlap_single {n : Nat} {s : Space} {es : Events}
    (hs : s.Valid n) (he : Valid n es) : maxOverlap n s es≤2^s.key.free := by
  apply Nat.le_trans (max_overlap_le hs he)
  rw [←models_length hs]
  apply card_le
  intro a _ h
  exact (Bool.and_eq_true_iff.mp h).1

theorem max_overlap_zero {n : Nat} {s : Space} {es : Events}
    (hs : s.Valid n) (he : Valid n es) (h : maxOverlap n s es=0) :
    card n (fun a => systemTest s.basis a && hit es a)=0 := by
  induction es with
  | nil => simp [card,hit]
  | cons t es ih =>
    have ht := he t (by simp)
    have hv : Valid n es := fun u hu => he u (by simp [hu])
    have z : overlap n s t=0 ∧ maxOverlap n s es=0 := by
      rw [maxOverlap] at h
      omega
    have q := ih hv z.2
    have e := overlap_exact hs ht
    have le := filter_or_le (words n)
      (fun a => systemTest s.basis a && systemTest t.basis a)
      (fun a => systemTest s.basis a && hit es a)
    change card n (fun a => systemTest s.basis a && (systemTest t.basis a || hit es a))=0
    simp only [Bool.and_or_distrib_left]
    change card n (fun a => (systemTest s.basis a && systemTest t.basis a) ||
      (systemTest s.basis a && hit es a))≤
        card n (fun a => systemTest s.basis a && systemTest t.basis a)+
        card n (fun a => systemTest s.basis a && hit es a) at le
    omega

/-- For each event subtract its largest overlap with a later event.
The later union contains that whole intersection, even if intersections
of several events overlap. -/
def treeBound (n : Nat) : Events → Nat
  | [] => 0
  | s::es => (2^s.key.free-maxOverlap n s es)+treeBound n es

theorem tree_bound_le_mass (n : Nat) (es : Events) : treeBound n es≤mass es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons s es ih =>
    change 2^s.key.free-maxOverlap n s es+treeBound n es≤2^s.key.free+mass es
    exact Nat.add_le_add (Nat.sub_le _ _) ih

theorem tree_bound_sound {n : Nat} {es : Events} (he : Valid n es) :
    card n (hit es)≤treeBound n es := by
  induction es with
  | nil => simp [card,hit,treeBound]
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    have prev := ih ht
    have le := max_overlap_le hs ht
    have single := max_overlap_single hs ht
    have eq := union_card n (systemTest s.basis) (hit es)
    change card n (hit (s::es))+card n (fun a => systemTest s.basis a && hit es a)=
      card n (systemTest s.basis)+card n (hit es) at eq
    rw [show card n (systemTest s.basis)=2^s.key.free from models_length hs] at eq
    simp only [treeBound]
    omega

/-- Equality with the naive sum certifies that all overlaps vanished
and hence the sum is exact. -/
theorem tree_bound_equal_mass {n : Nat} {es : Events} (he : Valid n es)
    (e : treeBound n es=mass es) : card n (hit es)=mass es := by
  induction es with
  | nil => simp [card,hit,mass]
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    have le := tree_bound_le_mass n es
    have small := max_overlap_single hs ht
    change 2^s.key.free-maxOverlap n s es+treeBound n es=2^s.key.free+mass es at e
    have z : maxOverlap n s es=0 := by omega
    have tail : treeBound n es=mass es := by omega
    have q := ih ht tail
    have no := max_overlap_zero hs ht z
    have eq := union_card n (systemTest s.basis) (hit es)
    change card n (hit (s::es))+card n (fun a => systemTest s.basis a && hit es a)=
      card n (systemTest s.basis)+card n (hit es) at eq
    rw [show card n (systemTest s.basis)=2^s.key.free from models_length hs,no,q] at eq
    change card n (hit (s::es))=2^s.key.free+mass es
    omega

theorem allowed_card_exact {n : Nat} {p : Problem} (hp : p.Valid n)
    (hc : Contained n p) :
    card n (allowed p)+card n (hit p.2)=2^p.1.key.free := by
  have e := union_card n (allowed p) (hit p.2)
  have dis : card n (fun a => allowed p a && hit p.2 a)=0 := by
    have z : card n (fun a => allowed p a && hit p.2 a)=card n (fun _ => false) := by
      apply card_congr
      intro a _
      cases h : hit p.2 a <;> simp [allowed,h]
    rw [z]
    simp [card]
  have covers : card n (fun a => allowed p a || hit p.2 a)=card n (systemTest p.1.basis) := by
    apply card_congr
    intro a len
    cases h : hit p.2 a
    · simp [allowed,h]
    · simp [allowed,h,contained_iff.mp hc a len h]
  rw [covers,dis,show card n (systemTest p.1.basis)=2^p.1.key.free from models_length hp.1] at e
  omega

theorem allowed_count {n : Nat} {p : Problem} (hp : p.Valid n) :
    countForms n p.1.basis (clauses p.2)=card n (allowed p) := by
  rw [count_forms_exact hp.1.1 (clauses_bounded hp.2)]
  unfold accepted card
  congr 1
  apply List.filter_congr
  intro a _
  rw [clauses_exact]
  rfl

def overlapEarly (n : Nat) (p : Problem) : Bool := treeBound n p.2<2^p.1.key.free

theorem overlap_early_positive {n : Nat} {p : Problem} (hp : p.Valid n)
    (hc : Contained n p) (e : overlapEarly n p=true) :
    0<countForms n p.1.basis (clauses p.2) := by
  have le := tree_bound_sound hp.2
  have eq := allowed_card_exact hp hc
  rw [allowed_count hp]
  have lt : treeBound n p.2<2^p.1.key.free := by simpa [overlapEarly] using e
  omega

/-- A bound at or below the base size is complete if the original
sum is also at or below that size. In the equality case no overlap
could have been subtracted, so the union fills the base. -/
theorem overlap_exact_small_mass {n : Nat} {p : Problem} (hp : p.Valid n)
    (hc : Contained n p) (small : mass p.2≤2^p.1.key.free) :
    overlapEarly n p=true ↔ countForms n p.1.basis (clauses p.2)>0 := by
  constructor
  · exact overlap_early_positive hp hc
  · intro pos
    cases e : overlapEarly n p
    · have le := tree_bound_le_mass n p.2
      have ge : 2^p.1.key.free≤treeBound n p.2 := by
        simpa [overlapEarly,Nat.not_lt] using e
      have h := tree_bound_equal_mass hp.2 (by omega : treeBound n p.2=mass p.2)
      have eq := allowed_card_exact hp hc
      rw [allowed_count hp] at pos
      omega
    · rfl

theorem reduced_four {n : Nat} {p : Problem} (hp : p.Valid n)
    (hc : Contained n p) (hr : Reduced n p) (small : p.2.length≤4) :
    overlapEarly n p=true ↔ countForms n p.1.basis (clauses p.2)>0 := by
  apply overlap_exact_small_mass hp hc
  have b := reduced_mass hp hc hr
  have le := Nat.mul_le_mul_right (2^p.1.key.free) small
  omega

end PvsNP.CNF.Affine.Union
