import PvsNP.CutRank.Profile

/-!
Record the surviving terminal domains of the existing signed recursion.
Every assignment is tested against the same list. A single coefficient
per distinct terminal suffices to express its net signed contribution.
-/
set_option autoImplicit false
namespace PvsNP.CutRank
open CNF.DecisionDiagram.Branching.CoverTable
open CNF.DecisionDiagram.Branching.CoverTable.Signed

/-- Keep only terminal domains with no blocked row at depth m.
    Both pruning guards and the two child states match fastStats. -/
def terminals : Nat → List Row → Box → List Box
  | m, rs, ds =>
    if blocked ds then [] else
    match m with
    | 0 => [ds]
    | n+1 =>
      let next := restrictDomains rs ds
      if next = ds then [] else
        terminals n (rs.map cutRow) ds ++ terminals n (rs.map cutRow) next

theorem terminals_nodes (m : Nat) (rs : List Row) (ds : Box) :
    2 * (terminals m rs ds).length ≤ (fastStats m rs ds).2 + 1 := by
  induction m generalizing rs ds with
  | zero => simp only [terminals,fastStats]; split <;> simp
  | succ m ih =>
    simp only [terminals,fastStats]
    split
    · simp
    · split
      · simp
      · have a := ih (rs.map cutRow) ds
        have b := ih (rs.map cutRow) (restrictDomains rs ds)
        simp only [List.length_append]
        omega

theorem nodup_unique {α : Type} [BEq α] [LawfulBEq α] (as : List α) :
    as.eraseDups.Nodup := by
  suffices ∀ n, as.length ≤ n → as.eraseDups.Nodup from this _ (Nat.le_refl _)
  intro n
  induction n generalizing as with
  | zero =>
    intro len
    have z : as = [] := List.length_eq_zero_iff.mp (by omega)
    simp [z]
  | succ n ih =>
    intro len
    cases as with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons,List.nodup_cons]
      constructor
      · simp [List.mem_eraseDups]
      · apply ih
        exact Nat.le_trans (List.length_filter_le ..) (by simpa using len)

def combine (c : Box → Int) (w : Bits) : List Box → Int
  | [] => 0
  | d::ds => c d * indicator (fits d w) + combine c w ds

theorem combine_zero (w : Bits) (ds : List Box) :
    combine (fun _ => 0) w ds = 0 := by
  induction ds <;> simp_all [combine]

theorem combine_sub (c d : Box → Int) (w : Bits) (pool : List Box) :
    combine (fun e => c e - d e) w pool = combine c w pool - combine d w pool := by
  induction pool with
  | nil => simp [combine]
  | cons a as ih =>
    simp only [combine,ih,Int.sub_mul]
    omega

def delta (d e : Box) : Int := if e = d then 1 else 0

theorem combine_delta (d : Box) (w : Bits) (pool : List Box) (nd : pool.Nodup) :
    combine (delta d) w pool = if d ∈ pool then indicator (fits d w) else 0 := by
  induction pool with
  | nil => simp [combine]
  | cons a as ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [combine,ih tail]
    by_cases h : a = d
    · subst a; simp [delta,no]
    · simp [delta,h,Ne.symm h]

/-- The coefficient of a domain is independent of the tested word.
    It is allowed to vanish after opposite signs are combined. -/
theorem terminal_profile {m : Nat} {rs : List Row} {ds : Box}
    (rect : Rectangular m rs) (len : ds.length = rs.length)
    (pool : List Box) (nd : pool.Nodup) (covers : terminals m rs ds ⊆ pool) :
    ∃ c : Box → Int, ∀ w : Bits, w.length = rs.length →
      combine c w pool = profile m rs ds w := by
  induction m generalizing rs ds with
  | zero =>
    by_cases h : blocked ds = true
    · exact ⟨fun _ => 0,fun w _ => (combine_zero w pool).trans (profile_blocked h _ _ w).symm⟩
    · have mem : ds ∈ pool := covers (by simp [terminals,h])
      refine ⟨delta ds,fun w _ => ?_⟩
      simp only [combine_delta _ _ _ nd,mem,ite_true,profile_zero rect]
  | succ m ih =>
    by_cases h : blocked ds = true
    · exact ⟨fun _ => 0,fun w _ => (combine_zero w pool).trans (profile_blocked h _ _ w).symm⟩
    by_cases same : restrictDomains rs ds = ds
    · refine ⟨fun _ => 0,fun w wl => ?_⟩
      rw [combine_zero,profile_step rect len wl,same,Int.sub_self]
    simp only [terminals,h,ite_false,same] at covers
    have a : terminals m (rs.map cutRow) ds ⊆ pool :=
      fun _ hd => covers (List.mem_append_left _ hd)
    have b : terminals m (rs.map cutRow) (restrictDomains rs ds) ⊆ pool :=
      fun _ hd => covers (List.mem_append_right _ hd)
    obtain ⟨ca,ha⟩ := ih (cut_rect rect) (by simpa using len) a
    obtain ⟨cb,hb⟩ := ih (cut_rect rect) (by simpa using restricted_length rs ds len) b
    refine ⟨fun d => ca d - cb d,fun w wl => ?_⟩
    rw [combine_sub,ha w (by simpa using wl),hb w (by simpa using wl),profile_step rect len wl]

theorem discard_zero (c : Box → Int) (w : Bits) (pool : List Box) :
    combine c w (pool.filter fun d => c d != 0) = combine c w pool := by
  induction pool with
  | nil => rfl
  | cons d ds ih =>
    by_cases zero : c d = 0 <;> simp [combine,zero,ih]

end PvsNP.CutRank
