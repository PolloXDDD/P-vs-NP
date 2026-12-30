import PvsNP.SignedDomains

/-!
Interpret the two pruning rules of Signed.fastStats on each assignment
separately. A live terminal contributes the indicator of a product of
unary domains. The signed sum of these profiles recovers acceptance.
-/
set_option autoImplicit false
namespace PvsNP.CutRank
open CNF.DecisionDiagram.Branching.CoverTable
open CNF.DecisionDiagram.Branching.CoverTable.Signed

abbrev Box := List Domain

def permitted (d : Domain) (b : Bool) : Bool := if b then d.2 else d.1

def fits : Box → Bits → Bool
  | [], [] => true
  | d::ds, b::bs => permitted d b && fits ds bs
  | _, _ => false

theorem fits_full {rs : List Row} {w : Bits} (len : w.length = rs.length) :
    fits (fullDomains rs) w = true := by
  induction rs generalizing w with
  | nil => cases w <;> simp_all [fullDomains,fits]
  | cons r rs ih =>
    cases w with
    | nil => simp at len
    | cons b bs =>
      have tail := ih (w := bs) (by simpa using len)
      simpa [fullDomains,List.replicate_succ,fits,permitted] using tail

theorem fits_blocked {ds : Box} (h : blocked ds = true) (w : Bits) :
    fits ds w = false := by
  induction ds generalizing w with
  | nil => simp [blocked] at h
  | cons d ds ih =>
    cases w with
    | nil => rfl
    | cons b bs =>
      simp only [blocked,List.any_cons,Bool.or_eq_true] at h
      rcases h with h | h
      · have bad : d.1 = false ∧ d.2 = false := by simpa using h
        simp [fits,permitted,bad]
      · simp [fits,ih h bs]

theorem choice_cut (r : Row) (b : Bool) :
    choice (cutRow r) b = (choice r b).tail := by cases b <;> rfl

theorem permitted_cut (r : Row) (d : Domain) (b : Bool) :
    permitted (restrictDomain r d) b =
      (permitted d b && !((choice r b).headD false)) := by cases b <;> rfl

theorem union_cons {a b : Bits} {m : Nat} (la : a.length = m+1)
    (lb : b.length = m+1) :
    union a b = (a.headD false || b.headD false) :: union a.tail b.tail := by
  cases a <;> cases b <;> first | rfl | simp_all

/-- A single row of the recursion acts on all assignment profiles
    at once, including those later eliminated by cancellation. -/
theorem collect_cut {rs : List Row} {m : Nat} {ds : Box} {w : Bits}
    (rect : Rectangular (m+1) rs) (len : ds.length = rs.length)
    (wl : w.length = rs.length) :
    (collect (m+1) rs w).tail = collect m (rs.map cutRow) w ∧
    fits (restrictDomains rs ds) w =
      (fits ds w && !((collect (m+1) rs w).headD false)) := by
  induction rs generalizing ds w with
  | nil =>
    cases ds <;> cases w <;> simp_all [collect,restrictDomains,fits,List.replicate_succ]
  | cons r rs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      cases w with
      | nil => simp at wl
      | cons b w =>
        have rr := rect r (by simp)
        have rt : Rectangular (m+1) rs := fun x hx => rect x (List.mem_cons_of_mem _ hx)
        have cc : (choice r b).length = m+1 := by cases b <;> simp [choice,rr]
        obtain ⟨ht,hf⟩ := ih (ds := ds) (w := w) rt (by simpa using len) (by simpa using wl)
        change (union (choice r b) (collect (m+1) rs w)).tail =
            union (choice (cutRow r) b) (collect m (rs.map cutRow) w) ∧
          (permitted (restrictDomain r d) b && fits (restrictDomains rs ds) w) =
            ((permitted d b && fits ds w) &&
              !((union (choice r b) (collect (m+1) rs w)).headD false))
        rw [union_cons cc (collect_rect_length rt _),List.tail_cons,ht,
          choice_cut,permitted_cut,hf,List.headD_cons]
        simp [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

def profile (m : Nat) (rs : List Row) (ds : Box) (w : Bits) : Int :=
  indicator (fits ds w && accepts m rs w)

theorem profile_blocked {ds : Box} (h : blocked ds = true) (m : Nat) (rs : List Row)
    (w : Bits) : profile m rs ds w = 0 := by
  simp [profile,fits_blocked h,indicator]

theorem profile_zero {rs : List Row} (rect : Rectangular 0 rs) (ds : Box) (w : Bits) :
    profile 0 rs ds w = indicator (fits ds w) := by
  have nil := List.length_eq_zero_iff.mp (collect_rect_length rect w)
  simp [profile,accepts,nil]

theorem profile_step {rs : List Row} {m : Nat} {ds : Box} {w : Bits}
    (rect : Rectangular (m+1) rs) (len : ds.length = rs.length)
    (wl : w.length = rs.length) :
    profile (m+1) rs ds w = profile m (rs.map cutRow) ds w -
      profile m (rs.map cutRow) (restrictDomains rs ds) w := by
  obtain ⟨tail,step⟩ := collect_cut rect len wl
  have len' := collect_rect_length rect w
  simp only [profile,accepts,step,←tail]
  cases h : collect (m+1) rs w with
  | nil => simp [h] at len'
  | cons b bs =>
    cases b <;> cases fits ds w <;> cases e : bs.all id <;> simp [indicator,e]

end PvsNP.CutRank
