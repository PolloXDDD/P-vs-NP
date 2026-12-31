import PvsNP.AffineLevelCost
import PvsNP.AffineFrontierBounds

/-! Canonical weighted intersection levels. A coefficient retains the
number of indexed selections with the same affine model set. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Weighted
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_congr)
open Frontier (Entry State value entryValue scalar compact)

def restrictW (n : Nat) (s : Space) (st : State) : State :=
  st.filterMap fun t => (intersect n s (relativeRows s t.1.basis)).map fun u => (u,t.2)

theorem restrict_valid {n : Nat} {s : Space} {st : State}
    (hs : s.Valid n) (ht : Frontier.Valid n st) : Frontier.Valid n (restrictW n s st) := by
  intro t hm
  obtain ⟨u,hu,e⟩ := List.mem_filterMap.mp hm
  cases h : intersect n s (relativeRows s u.1.basis) with
  | none => simp [h] at e
  | some q =>
    simp [h] at e
    subst t
    exact intersect_valid hs (relative_bounded (ht u hu).1) h

theorem restrict_value {n : Nat} {s : Space} {st : State} {a : Bits}
    (hs : s.Valid n) (ht : Frontier.Valid n st) (len : a.length=n) :
    value (restrictW n s st) a=if systemTest s.basis a then value st a else 0 := by
  induction st with
  | nil => simp [restrictW,value]
  | cons t ts ih =>
    have q := intersect_exact hs (relative_bounded (p:=s) (ht t (by simp)).1) len
    rw [relative_exact] at q
    have tail : Frontier.Valid n ts := fun u hu => ht u (by simp [hu])
    unfold restrictW
    rw [List.filterMap_cons]
    cases e : intersect n s (relativeRows s t.1.basis) with
    | none =>
      rw [e] at q
      change false=(systemTest s.basis a && systemTest t.1.basis a) at q
      change value (restrictW n s ts) a=_
      rw [ih tail,value]
      cases ep : systemTest s.basis a <;> cases et : systemTest t.1.basis a <;>
        simp [ep,et,entryValue,indicator] at q ⊢
    | some u =>
      rw [e] at q
      change systemTest u.basis a=(systemTest s.basis a && systemTest t.1.basis a) at q
      change value ((u,t.2)::restrictW n s ts) a=_
      rw [value,value,ih tail]
      simp only [entryValue,q]
      cases systemTest s.basis a <;> cases systemTest t.1.basis a <;>
        simp [indicator]

theorem restrict_mass (n : Nat) (s : Space) (st : State) :
    Frontier.mass (restrictW n s st)≤Frontier.mass st := by
  induction st with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    unfold restrictW
    rw [List.filterMap_cons]
    cases e : intersect n s (relativeRows s t.1.basis) <;>
      simp only [Option.map_none,Option.map_some,Frontier.mass] <;>
      change _ ≤ t.2.natAbs+Frontier.mass ts
    · change Frontier.mass (restrictW n s ts)≤_
      omega
    · rename_i u
      change t.2.natAbs+Frontier.mass (restrictW n s ts)≤_
      omega

def wlevel (n : Nat) : Events → Nat → State
  | [],_ => []
  | s::es,0 => compact ((s,1)::wlevel n es 0)
  | s::es,k+1 => compact (restrictW n s (wlevel n es k)++wlevel n es (k+1))

theorem wlevel_valid {n : Nat} {es : Events} (he : Union.Valid n es) (k : Nat) :
    Frontier.Valid n (wlevel n es k) := by
  induction es generalizing k with
  | nil => intro t ht; contradiction
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Union.Valid n es := fun u hu => he u (by simp [hu])
    cases k with
    | zero =>
      apply Frontier.compact_valid
      intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hs
      · exact ih ht 0 t hm
    | succ k =>
      apply Frontier.compact_valid
      intro t hm
      rcases List.mem_append.mp hm with hm | hm
      · exact restrict_valid hs (ih ht k) t hm
      · exact ih ht (k+1) t hm

theorem wlevel_value {n : Nat} {es : Events} (he : Union.Valid n es)
    (a : Bits) (len : a.length=n) (k : Nat) :
    value (wlevel n es k) a=Int.ofNat (binom (multiplicity es a) (k+1)) := by
  induction es generalizing k with
  | nil => cases k <;> rfl
  | cons s es ih =>
    have hs := he s (by simp)
    have ht : Union.Valid n es := fun u hu => he u (by simp [hu])
    cases k with
    | zero =>
      have v : Frontier.Valid n ((s,1)::wlevel n es 0) := by
        intro t hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hs
        · exact wlevel_valid ht 0 t hm
      rw [wlevel,Frontier.compact_value v len,value,ih ht 0,binom_one,binom_one,
        multiplicity_cons,entryValue]
      cases systemTest s.basis a <;> simp [indicator,Int.natCast_add]
    | succ k =>
      have v : Frontier.Valid n (restrictW n s (wlevel n es k)++wlevel n es (k+1)) := by
        intro t hm
        rcases List.mem_append.mp hm with hm | hm
        · exact restrict_valid hs (wlevel_valid ht k) t hm
        · exact wlevel_valid ht (k+1) t hm
      rw [wlevel,Frontier.compact_value v len,Frontier.value_append,
        restrict_value hs (wlevel_valid ht k) len,ih ht k,ih ht (k+1),multiplicity_cons]
      cases e : systemTest s.basis a
      · simp
      · simp only [ite_true]
        rw [Nat.add_comm 1 (multiplicity es a),binom]
        change (↑(binom (multiplicity es a) (k+1)):Int)+↑(binom (multiplicity es a) (k+2))=↑(binom (multiplicity es a) (k+1)+binom (multiplicity es a) (k+2))
        rw [Int.natCast_add]

theorem wlevel_mass (n : Nat) (es : Events) (k : Nat) :
    Frontier.mass (wlevel n es k)≤binom es.length (k+1) := by
  induction es generalizing k with
  | nil => exact Nat.zero_le _
  | cons s es ih =>
    cases k with
    | zero =>
      have h := Frontier.compact_mass ((s,1)::wlevel n es 0)
      have q := ih 0
      change Frontier.mass (compact ((s,1)::wlevel n es 0))≤1+Frontier.mass (wlevel n es 0) at h
      rw [Nat.zero_add,binom_one] at q
      rw [wlevel,Nat.zero_add,binom_one,List.length_cons]
      omega
    | succ k =>
      rw [wlevel,List.length_cons,binom]
      apply Nat.le_trans (Frontier.compact_mass _)
      rw [Frontier.mass_append]
      exact Nat.add_le_add (Nat.le_trans (restrict_mass n s _) (ih k)) (ih (k+1))

theorem wlevel_unique (n : Nat) (es : Events) (k : Nat) :
    Frontier.Unique (wlevel n es k) := by
  cases es with
  | nil => exact List.Pairwise.nil
  | cons s es => cases k <;> exact Frontier.compact_unique _

theorem wlevel_scalar {n : Nat} {es : Events} (he : Union.Valid n es) (k : Nat) :
    scalar (wlevel n es k)=Int.ofNat (Union.mass (level n es k)) := by
  rw [Frontier.scalar_exact (wlevel_valid he k),←mass_total (level_valid he k)]
  apply total_congr
  intro a len
  rw [wlevel_value he a len k,level_multiplicity he a len k]

end PvsNP.CNF.Affine.Union.Weighted
