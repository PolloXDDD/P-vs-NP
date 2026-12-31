import PvsNP.AffineFusion

/-! Decompose the complement of a conjunction of affine equations
into its first-failure cosets. This is a disjoint union; no negative
coefficient or assignment enumeration is necessary. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def rejectRows (n : Nat) (s : Space) : System → List Space
  | [] => []
  | r::rs =>
    if impliedRow s r then rejectRows n s rs
    else if refutedRow s r then [s]
    else
      (intersect n s [complementRow r]).toList ++
        ((intersect n s [r]).map fun t => rejectRows n t rs).getD []

def indicators : List Space → Bits → Int
  | [],_ => 0
  | s::ss,a => indicator (systemTest s.basis a)+indicators ss a

theorem indicators_append (s t : List Space) (a : Bits) :
    indicators (s++t) a=indicators s a+indicators t a := by
  induction s with
  | nil => simp [indicators]
  | cons u us ih => simp only [List.cons_append,indicators,ih]; omega

theorem reject_rows_valid {n : Nat} {s : Space} {rs : System}
    (hs : s.Valid n) (hr : Bounded n rs) : ∀ t∈rejectRows n s rs,t.Valid n := by
  induction rs generalizing s with
  | nil => intro t ht; contradiction
  | cons r rs ih =>
    have rb := hr r (by simp)
    have rt : Bounded n rs := fun u hu => hr u (by simp [hu])
    unfold rejectRows
    split
    · exact ih hs rt
    · split
      · intro t ht
        have e : t=s := by simpa using ht
        subst t
        exact hs
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · have e := Option.mem_toList.mp h
          exact intersect_valid hs (complement_bounded rb) e
        · cases e : intersect n s [r] with
          | none => simp [e] at h
          | some u =>
            simp only [e,Option.map_some,Option.getD_some] at h
            exact ih (intersect_valid hs (singleton_bounded rb) e) rt t h

theorem reject_rows_length (n : Nat) (s : Space) (rs : System) :
    (rejectRows n s rs).length≤rs.length := by
  induction rs generalizing s with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    unfold rejectRows
    split
    · have h := ih s
      simp only [List.length_cons]
      omega
    · split
      · simp
      · rw [List.length_append]
        cases e : intersect n s [complementRow r] <;> cases er : intersect n s [r] <;>
          simp only [Option.toList,Option.map_some,Option.map_none,Option.getD_some,
            Option.getD_none,List.length_nil,List.length_cons]
        · omega
        · next u => have q := ih u; omega
        · omega
        · next u v => have q := ih v; omega

theorem reject_rows_exact {n : Nat} {s : Space} {rs : System} {a : Bits}
    (hs : s.Valid n) (hr : Bounded n rs) (len : a.length=n) :
    indicators (rejectRows n s rs) a=
      indicator (systemTest s.basis a && !systemTest rs a) := by
  induction rs generalizing s with
  | nil => simp [rejectRows,indicators,systemTest,indicator]
  | cons r rs ih =>
    have rb := hr r (by simp)
    have rt : Bounded n rs := fun u hu => hr u (by simp [hu])
    unfold rejectRows
    change _=indicator (systemTest s.basis a && !(rowTest r a && systemTest rs a))
    split
    next yes =>
      rw [ih hs rt]
      cases ms : systemTest s.basis a
      · rfl
      · have m := (system_test_exact _ _).mp ms
        have row : rowTest r a=true := by
          exact (show Holds r a ↔ rowTest r a=true from by simp [Holds,rowTest]).mp
            (implied_row_sound hs len m yes)
        rw [row]
        rfl
    next no =>
      split
      next bad =>
        change indicator (systemTest s.basis a)+0=_
        cases ms : systemTest s.basis a
        · rfl
        · have m := (system_test_exact _ _).mp ms
          have row : rowTest r a=false := by
            apply Bool.eq_false_iff.mpr
            intro eq
            exact refuted_row_sound hs len m bad (by simpa [rowTest,Holds] using eq)
          rw [row]
          rfl
      next _ =>
        rw [indicators_append]
        have left := intersect_exact hs (complement_bounded rb) len
        have right := intersect_exact hs (singleton_bounded rb) len
        change Space.test (intersect n s [complementRow r]) a=
          (systemTest s.basis a && systemTest [complementRow r] a) at left
        change Space.test (intersect n s [r]) a=(systemTest s.basis a && systemTest [r] a) at right
        simp only [systemTest,List.all_cons,List.all_nil,Bool.and_true,complement_row_test] at left right
        change Space.test (intersect n s [complementRow r]) a=(systemTest s.basis a && !rowTest r a) at left
        change Space.test (intersect n s [r]) a=(systemTest s.basis a && rowTest r a) at right
        have lo : indicators (intersect n s [complementRow r]).toList a=
            indicator (systemTest s.basis a && !rowTest r a) := by
          cases e : intersect n s [complementRow r] with
          | none =>
            rw [e] at left
            change false=(systemTest s.basis a && !rowTest r a) at left
            rw [←left]
            rfl
          | some t =>
            rw [e] at left
            change systemTest t.basis a=(systemTest s.basis a && !rowTest r a) at left
            simp [indicators,left]
        have hi : indicators (((intersect n s [r]).map fun t => rejectRows n t rs).getD []) a=
            indicator (systemTest s.basis a && rowTest r a && !systemTest rs a) := by
          cases e : intersect n s [r] with
          | none =>
            rw [e] at right
            change false=(systemTest s.basis a && rowTest r a) at right
            simp [indicators,←right,indicator]
          | some t =>
            rw [e] at right
            change systemTest t.basis a=(systemTest s.basis a && rowTest r a) at right
            simp only [Option.map_some,Option.getD_some,ih (intersect_valid hs (singleton_bounded rb) e) rt,right]
        rw [lo,hi]
        cases systemTest s.basis a <;> cases rowTest r a <;> cases systemTest rs a <;> decide

/-- Each nonconstant cut drops dimension by one or more. At most
freeCount+1 first-failure cosets can be emitted, regardless of the
number of redundant equations in the clause event. -/
theorem reject_rows_rank_bound {n : Nat} {s : Space} {rs : System}
    (hs : s.Valid n) (hr : Bounded n rs) :
    (rejectRows n s rs).length≤s.key.free+1 := by
  induction rs generalizing s with
  | nil => simp [rejectRows]
  | cons r rs ih =>
    have rb := hr r (by simp)
    have rt : Bounded n rs := fun u hu => hr u (by simp [hu])
    unfold rejectRows
    split
    · exact ih hs rt
    · split
      · simp
      next bad =>
        rename_i notimp
        have witness : ∃ a : Bits,a.length=n ∧ Model s.basis a ∧ ¬Holds r a := by
          apply Classical.byContradiction
          intro no
          exact notimp ((implied_row_iff hs).mpr (fun a len m => by
            apply Classical.byContradiction
            intro bad
            exact no ⟨a,len,m,bad⟩))
        obtain ⟨a,len,m,no⟩ := witness
        rw [List.length_append]
        have lo : (intersect n s [complementRow r]).toList.length≤1 := by cases intersect n s [complementRow r] <;> simp
        cases e : intersect n s [r] with
        | none => simp; omega
        | some t =>
          have ht := intersect_valid hs (singleton_bounded rb) e
          have sub : Included n t s := fun w wl m => ((cut_model hs rb e w wl).mp m).1
          have nott : ¬Model t.basis a := fun mt => no ((cut_model hs rb e a len).mp mt).2
          have lt := dimension_lt ht hs sub len m nott
          have b := ih ht rt
          simp only [Option.map_some,Option.getD_some]
          omega

end PvsNP.CNF.Affine
