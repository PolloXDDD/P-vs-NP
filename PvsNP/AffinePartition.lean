import PvsNP.AffineProjectionExample

/-! Certified affine hyperplane partitions. A failed guard never
changes the expression: the proposed two children must have the
actual canonical keys of the two complementary intersections. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def complementRow (r : Row) : Row := (r.1,!r.2)

theorem complement_row_test (r : Row) (a : Bits) :
    rowTest (complementRow r) a= !rowTest r a := by
  unfold rowTest complementRow
  change (dot r.1 a== !r.2)= !(dot r.1 a==r.2)
  cases dot r.1 a <;> cases r.2 <;> decide

theorem singleton_bounded {n : Nat} {r : Row} (h : r.1.length≤n) :
    Bounded n [r] := by
  intro t ht
  have e : t=r := by simpa using ht
  subst t
  exact h

theorem complement_bounded {n : Nat} {r : Row} (h : r.1.length≤n) :
    Bounded n [complementRow r] := singleton_bounded h

theorem cut_partition {n : Nat} {p : Space} {r : Row} {a : Bits}
    (hp : p.Valid n) (hr : r.1.length≤n) (len : a.length=n) :
    indicator (systemTest p.basis a)=
      indicator (Space.test (intersect n p [r]) a)+
      indicator (Space.test (intersect n p [complementRow r]) a) := by
  rw [intersect_exact hp (singleton_bounded hr) len,
    intersect_exact hp (complement_bounded hr) len]
  simp only [systemTest,List.all_cons,List.all_nil,Bool.and_true,
    complement_row_test]
  cases List.all p.basis (fun r => rowTest r a) <;> cases rowTest r a <;> decide

def matchesSpace (s : Option Space) (t : Space) : Bool :=
  match s with
  | none => false
  | some u => u.key==t.key

theorem matches_exact {n : Nat} {s : Option Space} {t : Space} {a : Bits}
    (hs : ∀ u,s=some u → u.Valid n) (ht : t.Valid n)
    (h : matchesSpace s t=true) (len : a.length=n) :
    Space.test s a=systemTest t.basis a := by
  cases s with
  | none => contradiction
  | some u =>
    have e : u.key=t.key := by simpa [matchesSpace] using h
    exact Frontier.same_test (hs u rfl) ht e len

/-- For a potential codimension-one child, select one of its equations
which is not implied by the parent; the canonical guard certifies
that adding exactly that equation produces the child. -/
def difference (n : Nat) (p q : Space) : Option Space :=
  if p.key.free==q.key.free+1 then
    match q.basis.find? (fun r => !impliedRow p r) with
    | none => none
    | some r =>
      if matchesSpace (intersect n p [r]) q then intersect n p [complementRow r]
      else none
  else none

theorem difference_valid {n : Nat} {p q t : Space}
    (hp : p.Valid n) (hq : q.Valid n) (h : difference n p q=some t) : t.Valid n := by
  unfold difference at h
  split at h
  · cases er : q.basis.find? (fun r => !impliedRow p r) with
    | none => simp [er] at h
    | some r =>
      rw [er] at h
      simp only at h
      split at h
      · exact intersect_valid hp (complement_bounded (hq.1 r (List.mem_of_find?_eq_some er))) h
      · contradiction
  · contradiction

theorem difference_partition {n : Nat} {p q t : Space} {a : Bits}
    (hp : p.Valid n) (hq : q.Valid n) (h : difference n p q=some t)
    (len : a.length=n) :
    indicator (systemTest p.basis a)=
      indicator (systemTest q.basis a)+indicator (systemTest t.basis a) := by
  unfold difference at h
  split at h
  · cases er : q.basis.find? (fun r => !impliedRow p r) with
    | none => simp [er] at h
    | some r =>
      rw [er] at h
      simp only at h
      split at h
      next matchQ =>
        have hr := hq.1 r (List.mem_of_find?_eq_some er)
        have m := matches_exact (fun _ e => intersect_valid hp (singleton_bounded hr) e)
          hq matchQ len
        have c := cut_partition hp hr len
        rw [m,h] at c
        exact c
      next => contradiction
  · contradiction

/-- A candidate common parent of parallel cosets. Drop one separating
equation and XOR it into every other equation refuted by the other
space. The pivot XOR itself becomes a harmless zero row. -/
def weaken (q : Space) (r : Row) (rs : System) : System :=
  rs.map fun s => if refutedRow q s then addRow s r else s

theorem weaken_bounded {n : Nat} {q : Space} {r : Row} {rs : System}
    (hr : r.1.length≤n) (hs : Bounded n rs) : Bounded n (weaken q r rs) := by
  intro t ht
  obtain ⟨s,hs',rfl⟩ := List.mem_map.mp ht
  split
  · change (addBits s.1 r.1).length≤n
    rw [add_bits_length]
    exact Nat.max_le.mpr ⟨hs s hs',hr⟩
  · exact hs s hs'

def join (n : Nat) (s t : Space) : Option Space :=
  if s.key.free==t.key.free && s.key != t.key then
    match s.basis.find? (refutedRow t) with
    | none => none
    | some r =>
      match normalizeSpace n (weaken t r s.basis) with
      | none => none
      | some p =>
        if matchesSpace (intersect n p [r]) s &&
          matchesSpace (intersect n p [complementRow r]) t then some p
        else none
  else none

theorem join_valid {n : Nat} {s t p : Space}
    (hs : s.Valid n) (h : join n s t=some p) : p.Valid n := by
  unfold join at h
  split at h
  · cases er : s.basis.find? (refutedRow t) with
    | none => simp [er] at h
    | some r =>
      rw [er] at h
      simp only at h
      cases ep : normalizeSpace n (weaken t r s.basis) with
      | none => simp [ep] at h
      | some u =>
        rw [ep] at h
        simp only at h
        split at h
        · have e := Option.some.inj h
          subst p
          exact (normalize_space_valid (weaken_bounded (hs.1 r (List.mem_of_find?_eq_some er)) hs.1) ep).1
        · contradiction
  · contradiction

theorem join_partition {n : Nat} {s t p : Space} {a : Bits}
    (hs : s.Valid n) (ht : t.Valid n) (h : join n s t=some p) (len : a.length=n) :
    indicator (systemTest p.basis a)=
      indicator (systemTest s.basis a)+indicator (systemTest t.basis a) := by
  have hp := join_valid hs h
  unfold join at h
  split at h
  · cases er : s.basis.find? (refutedRow t) with
    | none => simp [er] at h
    | some r =>
      rw [er] at h
      simp only at h
      cases ep : normalizeSpace n (weaken t r s.basis) with
      | none => simp [ep] at h
      | some u =>
        rw [ep] at h
        simp only at h
        split at h
        next both =>
          have e := Option.some.inj h
          subst p
          have hr := hs.1 r (List.mem_of_find?_eq_some er)
          obtain ⟨m,m'⟩ := Bool.and_eq_true_iff.mp both
          have e1 := matches_exact (fun _ e => intersect_valid hp (singleton_bounded hr) e) hs m len
          have e2 := matches_exact (fun _ e => intersect_valid hp (complement_bounded hr) e) ht m' len
          have ev := cut_partition hp hr len
          rwa [e1,e2] at ev
        next => contradiction
  · contradiction

end PvsNP.CNF.Affine
