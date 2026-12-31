import PvsNP.AffineTripleCover

/-! Exact three-event union inference. A candidate super-space is
generated from common implied equations; it is accepted only when
the exact finite three-event coverage count fills that space. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Triple

def commonRows (s t u : Space) : System :=
  s.basis.filter fun r => impliedRow t r && impliedRow u r

theorem common_bounded {n : Nat} {s t u : Space} (hs : s.Valid n) :
    Bounded n (commonRows s t u) :=
  fun r h => hs.1 r (List.mem_filter.mp h).1

def merge (n : Nat) (s t u : Space) : Option Space := do
  let p ← normalizeSpace n (commonRows s t u)
  if higherCount n 3 (p,[s,t,u])==some 0 then some p else none

theorem candidate_contains {n : Nat} {s t u p : Space}
    (hs : s.Valid n) (ht : t.Valid n) (hu : u.Valid n)
    (e : normalizeSpace n (commonRows s t u)=some p) :
    Contained n (p,[s,t,u]) := by
  have eq := (normalize_space_valid (common_bounded (t:=t) (u:=u) hs) e).2.1
  intro v hv a len m
  apply (eq a len).mpr
  intro r hr
  obtain ⟨mem,yes⟩ := List.mem_filter.mp hr
  obtain ⟨et,eu⟩ := Bool.and_eq_true_iff.mp yes
  simp at hv
  rcases hv with rfl | rfl | rfl
  · exact m r mem
  · exact (implied_row_iff ht).mp et a len m
  · exact (implied_row_iff hu).mp eu a len m

theorem candidate_info {n : Nat} {s t u p : Space}
    (hs : s.Valid n) (ht : t.Valid n) (hu : u.Valid n)
    (e : normalizeSpace n (commonRows s t u)=some p) :
    (Problem.Valid n (p,[s,t,u])) ∧ Contained n (p,[s,t,u]) := by
  refine ⟨⟨(normalize_space_valid (common_bounded (t:=t) (u:=u) hs) e).1,?_⟩,
    candidate_contains hs ht hu e⟩
  intro v hv
  simp at hv
  rcases hv with rfl | rfl | rfl
  · exact hs
  · exact ht
  · exact hu

theorem candidate_exact {n : Nat} {s t u p : Space}
    (hv : Problem.Valid n (p,[s,t,u])) (hc : Contained n (p,[s,t,u]))
    (zero : higherCount n 3 (p,[s,t,u])=some 0) :
    ∀ a : Bits,a.length=n → systemTest p.basis a=hit [s,t,u] a := by
  have cnt := higher_count_sound hv hc zero
  rw [allowed_count hv] at cnt
  have no := card_zero_iff.mp cnt.symm
  intro a len
  have bad := no a len
  have inside := contained_iff.mp hc a len
  change (systemTest p.basis a && !hit [s,t,u] a)=false at bad
  cases ep : systemTest p.basis a <;> cases eh : hit [s,t,u] a <;> simp_all

theorem merge_info {n : Nat} {s t u p : Space}
    (hs : s.Valid n) (ht : t.Valid n) (hu : u.Valid n)
    (e : merge n s t u=some p) :
    p.Valid n ∧ ∀ a : Bits,a.length=n → systemTest p.basis a=hit [s,t,u] a := by
  unfold merge at e
  cases ec : normalizeSpace n (commonRows s t u) with
  | none => simp [ec] at e
  | some q =>
    obtain ⟨hv,hc⟩ := candidate_info hs ht hu ec
    rw [ec] at e
    change (if higherCount n 3 (q,[s,t,u])==some 0 then some q else none)=some p at e
    split at e
    next yes =>
      cases e
      exact ⟨hv.1,candidate_exact hv hc (beq_iff_eq.mp yes)⟩
    next => contradiction

/-- The cardinality test is complete for the selected candidate.
This does not assert that the common-row construction finds every
possible affine hull. -/
theorem merge_complete_candidate {n : Nat} {s t u p : Space}
    (hs : s.Valid n) (ht : t.Valid n) (hu : u.Valid n)
    (e : normalizeSpace n (commonRows s t u)=some p)
    (covers : ∀ a : Bits,a.length=n → systemTest p.basis a=hit [s,t,u] a) :
    merge n s t u=some p := by
  obtain ⟨hv,hc⟩ := candidate_info hs ht hu e
  have z : card n (allowed (p,[s,t,u]))=0 := by
    apply card_zero_iff.mpr
    intro a len
    change (systemTest p.basis a && !hit [s,t,u] a)=false
    rw [covers a len]
    cases hit [s,t,u] a <;> rfl
  have count := allowed_count hv
  rw [z] at count
  have h := all_levels_exact hv.2
  change level n [s,t,u] 3=[] at h
  have ec : higherCount n 3 (p,[s,t,u])=
      some (2^p.key.free+negativeMass n [s,t,u] 3-positiveMass n [s,t,u] 3) := by
    simp [higherCount,h]
  have eq := higher_count_sound hv hc ec
  rw [count] at eq
  unfold merge
  simp [e,ec,eq]

end PvsNP.CNF.Affine.Union.Triple
