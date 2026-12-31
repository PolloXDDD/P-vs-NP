import PvsNP.AffineMultiplicity

/-! Materialize only the chosen pair intersections behind the greedy
tree bound. Their subtraction has a certified pointwise meaning:
a hit event can cancel at most one contribution and the last hit
event cannot be cancelled. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open ParityProjection (words)
open DecisionDiagram.Branching.CoverTable.Signed (total indicator total_add total_congr)

def bestCharge (n : Nat) (s : Space) : Events → Option Space
  | [] => none
  | t::es =>
    let a := intersect n s (relativeRows s t.basis)
    let b := bestCharge n s es
    if size a≥size b then a else b

theorem best_charge_size (n : Nat) (s : Space) (es : Events) :
    size (bestCharge n s es)=maxOverlap n s es := by
  induction es with
  | nil => rfl
  | cons t es ih =>
    unfold bestCharge maxOverlap overlap
    dsimp only
    split
    next ge => rw [←ih,Nat.max_eq_left ge]
    next no => rw [←ih,Nat.max_eq_right (by omega)]

theorem best_charge_info {n : Nat} {s q : Space} {es : Events}
    (hs : s.Valid n) (he : Valid n es) (e : bestCharge n s es=some q) :
    q.Valid n ∧ ∀ a : Bits,a.length=n → systemTest q.basis a=true →
      systemTest s.basis a=true ∧ hit es a=true := by
  induction es with
  | nil => contradiction
  | cons t es ih =>
    have ht := he t (by simp)
    have hv : Valid n es := fun u hu => he u (by simp [hu])
    unfold bestCharge at e
    dsimp only at e
    split at e
    · refine ⟨intersect_valid hs (relative_bounded ht.1) e,?_⟩
      intro a len yes
      have ex := intersect_exact hs (relative_bounded (p:=s) ht.1) len
      rw [relative_exact,e] at ex
      change systemTest q.basis a=(systemTest s.basis a && systemTest t.basis a) at ex
      rw [yes] at ex
      obtain ⟨a1,a2⟩ := Bool.and_eq_true_iff.mp ex.symm
      exact ⟨a1,List.any_eq_true.mpr ⟨t,by simp,a2⟩⟩
    · obtain ⟨hq,ex⟩ := ih hv e
      refine ⟨hq,?_⟩
      intro a len yes
      obtain ⟨a1,a2⟩ := ex a len yes
      obtain ⟨z,hz,h⟩ := List.any_eq_true.mp a2
      exact ⟨a1,List.any_eq_true.mpr ⟨z,by simp [hz],h⟩⟩

def charges (n : Nat) : Events → Events
  | [] => []
  | s::es => (bestCharge n s es).toList++charges n es

theorem charges_length (n : Nat) (es : Events) : (charges n es).length≤es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons s es ih =>
    unfold charges
    cases bestCharge n s es <;> simp <;> omega

theorem charges_valid {n : Nat} {es : Events} (he : Valid n es) : Valid n (charges n es) := by
  induction es with
  | nil => exact he
  | cons s es ih =>
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    unfold charges
    cases e : bestCharge n s es with
    | none => exact ih ht
    | some q =>
      intro t ht'
      change t∈q::charges n es at ht'
      rcases List.mem_cons.mp ht' with rfl | mem
      · exact (best_charge_info (he s (by simp)) ht e).1
      · exact ih ht t mem

theorem charges_mass {n : Nat} {es : Events} (he : Valid n es) :
    treeBound n es+mass (charges n es)=mass es := by
  induction es with
  | nil => rfl
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    have le := max_overlap_single hs ht
    have e := best_charge_size n s es
    have tail := ih ht
    change (2^s.key.free-maxOverlap n s es+treeBound n es)+
      mass ((bestCharge n s es).toList++charges n es)=2^s.key.free+mass es
    cases ep : bestCharge n s es with
    | none =>
      rw [ep] at e
      change 0=maxOverlap n s es at e
      change 2^s.key.free-maxOverlap n s es+treeBound n es+mass (charges n es)=2^s.key.free+mass es
      omega
    | some q =>
      rw [ep] at e
      change 2^q.key.free=maxOverlap n s es at e
      change 2^s.key.free-maxOverlap n s es+treeBound n es+
        (2^q.key.free+mass (charges n es))=2^s.key.free+mass es
      omega

def Dominates (n : Nat) (es cs : Events) : Prop :=
  ∀ a : Bits,a.length=n →
    multiplicity cs a+(if hit es a then 1 else 0)≤multiplicity es a

theorem charges_dominate {n : Nat} {es : Events} (he : Valid n es) :
    Dominates n es (charges n es) := by
  intro a len
  induction es with
  | nil => simp [charges,multiplicity,hit]
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    have tail := ih ht
    change multiplicity ((bestCharge n s es).toList++charges n es) a+
      (if systemTest s.basis a || hit es a then 1 else 0)≤multiplicity (s::es) a
    rw [multiplicity_cons]
    cases e : bestCharge n s es with
    | none =>
      change multiplicity (charges n es) a+(if systemTest s.basis a || hit es a then 1 else 0)≤
        (if systemTest s.basis a then 1 else 0)+multiplicity es a
      cases h : systemTest s.basis a <;> cases h' : hit es a <;> simp [h'] at tail ⊢ <;> omega
    | some q =>
      have ex := (best_charge_info hs ht e).2 a len
      change multiplicity (q::charges n es) a+(if systemTest s.basis a || hit es a then 1 else 0)≤
        (if systemTest s.basis a then 1 else 0)+multiplicity es a
      rw [multiplicity_cons]
      cases h : systemTest s.basis a <;> cases h' : hit es a <;> cases hq : systemTest q.basis a <;>
        simp [h,h',hq] at tail ex ⊢ <;> omega

theorem total_le (n : Nat) {f g : Bits → Int}
    (h : ∀ a : Bits,a.length=n → f a≤g a) : total n f≤total n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [total]
    exact Int.add_le_add (ih fun a len => h (false::a) (by simp [len]))
      (ih fun a len => h (true::a) (by simp [len]))

theorem mass_total {n : Nat} {es : Events} (he : Valid n es) :
    total n (fun a => Int.ofNat (multiplicity es a))=Int.ofNat (mass es) := by
  induction es with
  | nil =>
    change total n (fun _ => 0)=0
    have e := total_filter_length n (fun _ => false)
    have z : (List.filter (fun _ : Bits => false) (words n))=[] := List.filter_eq_nil_iff.mpr (by simp)
    simpa [indicator,z] using e
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    have e : total n (fun a => Int.ofNat (multiplicity (s::es) a))=
      total n (fun a => indicator (systemTest s.basis a)+Int.ofNat (multiplicity es a)) := by
      apply total_congr
      intro a _
      rw [multiplicity_cons]
      cases systemTest s.basis a <;> simp [indicator,Int.natCast_add]
    rw [e,total_add,ih ht,total_filter_length,←models,models_length hs]
    change Int.ofNat (2^s.key.free)+Int.ofNat (mass es)=Int.ofNat (2^s.key.free+mass es)
    rfl

theorem dominates_count {n : Nat} {es cs : Events}
    (he : Valid n es) (hc : Valid n cs) (h : Dominates n es cs) :
    mass cs+card n (hit es)≤mass es := by
  have e : total n (fun a => Int.ofNat (multiplicity cs a)+indicator (hit es a))≤
      total n (fun a => Int.ofNat (multiplicity es a)) := by
    apply total_le
    intro a len
    have h' := h a len
    cases e : hit es a <;> simp [e,indicator] at h' ⊢ <;> omega
  rw [total_add,mass_total hc,mass_total he,total_filter_length] at e
  change Int.ofNat (mass cs)+Int.ofNat (card n (hit es))≤Int.ofNat (mass es) at e
  change (↑(mass cs) : Int)+↑(card n (hit es))≤↑(mass es) at e
  omega

end PvsNP.CNF.Affine.Union
