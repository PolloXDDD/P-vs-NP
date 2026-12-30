import PvsNP.TimeSpace.Counting
import PvsNP.TimeSpace.Words
import PvsNP.CNFBound.Lower

/-!
A time-space tradeoff on the concrete language of canonical CNF words.
No uniformity or runtime bound is needed on the yes side. Time and
space are charged on the same unsatisfiable instances.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF CNFBound

/-- Accept every satisfiable canonical word of length n eventually. -/
def AcceptsYes (m : Machine) (n : Nat) : Prop :=
  ∀ f : Formula, (formulaCode f).length = n → Satisfiable f →
    ∃ t, m.eval (formulaCode f) [] t = some true

def CheapNo (m : Machine) (T s : Nat) (f : Formula) : Prop :=
  Storage m (formulaCode f) T s ∧ m.eval (formulaCode f) [] T = some false

/-- On every unsatisfiable canonical word, reject within T steps and
    keep every nonblank symbol within s of the work head. -/
def RejectsNo (m : Machine) (n T s : Nat) : Prop :=
  ∀ f : Formula, (formulaCode f).length = n → ¬ Satisfiable f → CheapNo m T s f

theorem subset_bound {n k T s : Nat} (scale : Scale n k) (m : Machine)
    (yes : AcceptsYes m n) (ids : List Table) (nd : ids.Nodup) (sub : ids ⊆ family k)
    (cheap : ∀ xs ∈ ids, CheapNo m T s (instanceCNF k n xs xs)) :
    ids.length ≤ choices m.q s ^ (T / middle k n) := by
  let left := fun xs => formulaCode (side k false xs)
  let right := fun xs => formulaCode (side k true xs)
  let band := formulaCode (center k n)
  have len : band.length = middle k n := center_length scale
  have pos : 0 < band.length := len.symm ▸ scale.middle_room.1
  rw [←len]
  apply fooling m ids left right band (chunk k) T s false nd
    (fun _ h => side_length scale.large _ (sub h)) pos
  · intro xs hx
    have h := cheap xs hx
    unfold CheapNo at h
    rw [instance_code] at h
    exact h
  · intro xs hx ys hy ne
    have h := yes _ (instance_length scale (sub hx) (sub hy))
      ((instance_sat n (sub hx) (sub hy)).mpr ne)
    rw [instance_code] at h
    exact Or.inl h

theorem family_bound {n k T s : Nat} (scale : Scale n k) (m : Machine)
    (yes : AcceptsYes m n) (no : RejectsNo m n T s) :
    2^(payload k) ≤ choices m.q s ^ (T / middle k n) := by
  have cheap (xs : Table) (h : xs ∈ family k) :
      CheapNo m T s (instanceCNF k n xs xs) :=
    no _ (instance_length scale h h) (fun sat => (instance_sat n h h).mp sat rfl)
  have upper := subset_bound scale m yes (family k) (table_unique ..) (fun _ h => h) cheap
  simpa only [family,table_count,payload] using upper

/-- A tradeoff at every sufficiently large length, with no dependence
    of the threshold on the control size, the budgets or the machine. -/
theorem time_space (m : Machine) {n T s : Nat} (large : threshold ≤ n)
    (yes : AcceptsYes m n) (no : RejectsNo m n T s) :
    n*n ≤ 256 * (T * (m.q.log2 + 4*s + 4)) * n.log2 := by
  obtain ⟨k,scale⟩ := choose_scale n large
  have h := tradeoff (family_bound scale m yes no)
  exact Nat.le_trans scale.square (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 256 h))

/-- The usual span of visited work cells suffices. The formula length
    is fixed and every input in the hypothesis is well formed. -/
theorem canonical (m : Machine) {n T s : Nat} (large : threshold ≤ n)
    (correct : ∀ f : Formula, (formulaCode f).length = n → Answers m (formulaCode f) T)
    (space : ∀ f : Formula, (formulaCode f).length = n → ¬ Satisfiable f →
      Span m (formulaCode f) T s) :
    n*n ≤ 256 * (T * (m.q.log2 + 4*s + 4)) * n.log2 := by
  apply time_space m large
  · intro f len sat
    obtain ⟨b,run,h⟩ := correct f len
    have e := h.mp ((language_iff_sat f).mpr sat)
    exact ⟨T,e ▸ run⟩
  · intro f len unsat
    obtain ⟨b,run,h⟩ := correct f len
    have ne : b ≠ true := fun e => unsat ((language_iff_sat f).mp (h.mpr e))
    refine ⟨(space f len unsat).storage,?_⟩
    cases b <;> simp_all

theorem decider_yes {m : Machine} {p : Bound} (dec : Decides m p LanguageOfCNF)
    (n : Nat) : AcceptsYes m n := by
  intro f _ sat
  obtain ⟨b,run,h⟩ := dec (formulaCode f)
  have e := h.mp ((language_iff_sat f).mpr sat)
  exact ⟨_,e ▸ run⟩

/-- When the product is too small some canonical unsatisfiable word
    escapes both budgets taken together. A correct decider cannot
    compensate by spending additional time on satisfiable words. -/
theorem hard_no (m : Machine) {n T s : Nat} (large : threshold ≤ n)
    (yes : AcceptsYes m n)
    (small : 256 * (T * (m.q.log2 + 4*s + 4)) * n.log2 < n*n) :
    ∃ f : Formula, (formulaCode f).length = n ∧ ¬ Satisfiable f ∧
      ¬ (Span m (formulaCode f) T s ∧ m.eval (formulaCode f) [] T = some false) := by
  apply Classical.byContradiction
  intro bad
  apply Nat.not_le_of_lt small
  apply time_space m large yes
  intro f len unsat
  have h : Span m (formulaCode f) T s ∧ m.eval (formulaCode f) [] T = some false :=
    Classical.byContradiction fun no => bad ⟨f,len,unsat,no⟩
  exact ⟨h.1.storage,h.2⟩

end PvsNP.TimeSpace
