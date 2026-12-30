import PvsNP.FastLabels

/-! Exact partial-assignment residuals of ordinary CNF. A satisfied
clause disappears; an unsatisfied fixed literal disappears; an empty
clause remains. Variable names are not renumbered. -/
set_option autoImplicit false
namespace PvsNP.CNF.Residual

def satisfies (a : Nat → Bool) (f : Formula) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.index=l.positive

def extend (w : Bits) (a : Nat → Bool) : Nat → Bool :=
  fun i => w[i]?.getD (a i)

def fixedTrue (w : Bits) (l : Literal) : Bool :=
  w[l.index]? == some l.positive

def unfixed (w : Bits) (l : Literal) : Bool :=
  w[l.index]?.isNone

def clause (w : Bits) (c : Clause) : Option Clause :=
  if c.any (fixedTrue w) then none else some (c.filter (unfixed w))

def formula (w : Bits) (f : Formula) : Formula :=
  f.filterMap (clause w)

theorem fixed_true {w : Bits} {l : Literal} :
    fixedTrue w l=true ↔ w[l.index]?=some l.positive := by
  simp [fixedTrue]

theorem unfixed_iff {w : Bits} {l : Literal} :
    unfixed w l=true ↔ w[l.index]?=none := by
  simp [unfixed]

theorem fixed_value {w : Bits} {l : Literal} {a : Nat → Bool}
    (h : fixedTrue w l=true) : extend w a l.index=l.positive := by
  simp [extend,fixed_true.mp h]

theorem unfixed_value {w : Bits} {l : Literal} {a : Nat → Bool}
    (h : unfixed w l=true) : extend w a l.index=a l.index := by
  simp [extend,unfixed_iff.mp h]

theorem true_or_unfixed {w : Bits} {l : Literal} {a : Nat → Bool}
    (h : extend w a l.index=l.positive) :
    fixedTrue w l=true ∨ unfixed w l=true := by
  cases e : w[l.index]? with
  | none => exact .inr (unfixed_iff.mpr e)
  | some b =>
    have eq : b=l.positive := by simpa [extend,e] using h
    exact .inl (fixed_true.mpr (e.trans (congrArg some eq)))

theorem satisfies_residual (w : Bits) (f : Formula) (a : Nat → Bool) :
    satisfies a (formula w f) ↔ satisfies (extend w a) f := by
  constructor
  · intro h c hc
    cases yes : c.any (fixedTrue w) with
    | true =>
      obtain ⟨l,hl,ht⟩ := List.any_eq_true.mp yes
      exact ⟨l,hl,fixed_value ht⟩
    | false =>
      have mem : c.filter (unfixed w) ∈ formula w f :=
        List.mem_filterMap.mpr ⟨c,hc,by simp [clause,yes]⟩
      obtain ⟨l,hl,eq⟩ := h _ mem
      obtain ⟨orig,keep⟩ := List.mem_filter.mp hl
      exact ⟨l,orig,(unfixed_value keep).trans eq⟩
  · intro h c hc
    obtain ⟨orig,mem,eq⟩ := List.mem_filterMap.mp hc
    cases yes : orig.any (fixedTrue w) with
    | true => simp [clause,yes] at eq
    | false =>
      have ec : orig.filter (unfixed w)=c := by simpa [clause,yes] using eq
      obtain ⟨l,hl,hs⟩ := h orig mem
      have keep : unfixed w l=true := by
        rcases true_or_unfixed hs with fixed | unknown
        · have bad := List.any_eq_true.mpr ⟨l,hl,fixed⟩
          rw [yes] at bad
          contradiction
        · exact unknown
      exact ⟨l,ec ▸ List.mem_filter.mpr ⟨hl,keep⟩,(unfixed_value keep).symm.trans hs⟩

def prefixFits (w : Bits) (a : Nat → Bool) : Prop :=
  ∀ i b, w[i]?=some b → a i=b

theorem extend_fits (w : Bits) (a : Nat → Bool) : prefixFits w (extend w a) := by
  intro i b h
  simp [extend,h]

theorem extend_eq {w : Bits} {a : Nat → Bool} (h : prefixFits w a) : extend w a=a := by
  funext i
  cases e : w[i]? with
  | none => simp [extend,e]
  | some b => simp [extend,e,h i b e]

/-- A prefix is extendible to a satisfying assignment precisely when
    its residual is satisfiable. -/
theorem sat_iff_extension (w : Bits) (f : Formula) :
    Satisfiable (formula w f) ↔ ∃ a, prefixFits w a ∧ satisfies a f := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨extend w a,extend_fits w a,(satisfies_residual w f a).mp h⟩
  · rintro ⟨a,hp,h⟩
    exact ⟨a,(satisfies_residual w f a).mpr (by rw [extend_eq hp]; exact h)⟩

theorem sat_empty (f : Formula) : Satisfiable (formula [] f) ↔ Satisfiable f := by
  rw [sat_iff_extension]
  constructor
  · rintro ⟨a,_,h⟩; exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,by simp [prefixFits],h⟩

theorem flatMap_filter_length {α β : Type} (p : α → Bool) (g : α → List β)
    (xs : List α) : ((xs.filter p).flatMap g).length ≤ (xs.flatMap g).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h,List.flatMap_cons] at ih ⊢ <;> omega

theorem clause_length_le (w : Bits) (c : Clause) :
    (clauseCode (c.filter (unfixed w))).length ≤ (clauseCode c).length := by
  have h := flatMap_filter_length (unfixed w) litCode c
  simp [clauseCode] at h ⊢
  omega

theorem formula_length_le (w : Bits) (f : Formula) :
    (formulaCode (formula w f)).length ≤ (formulaCode f).length := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c f ih =>
    cases b : c.any (fixedTrue w) with
    | false =>
      simp only [formula,List.filterMap_cons,clause,b,Bool.false_eq_true,ite_false,
        formulaCode,List.flatMap_cons,List.length_append] at *
      have le := clause_length_le w c
      omega
    | true =>
      simp only [formula,List.filterMap_cons,clause,b,ite_true,formulaCode,
        List.flatMap_cons,List.length_append] at *
      omega


theorem prefix_append {w : Bits} {a : Nat → Bool} {b : Bool} :
    prefixFits (w++[b]) a ↔ prefixFits w a ∧ a w.length=b := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i v e
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
      exact h i v (by rw [List.getElem?_append_left lt]; exact e)
    · apply h w.length b
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
  · rintro ⟨hp,hb⟩ i v e
    by_cases lt : i<w.length
    · rw [List.getElem?_append_left lt] at e
      exact hp i v e
    · rw [List.getElem?_append_right (by omega)] at e
      rw [List.getElem?_singleton] at e
      split at e
      · rename_i sub
        have eq : i=w.length := by omega
        subst i
        exact hb.trans (Option.some.inj e)
      · contradiction


theorem sat_branch (w : Bits) (f : Formula) :
    Satisfiable (formula w f) ↔
      Satisfiable (formula (w++[false]) f) ∨ Satisfiable (formula (w++[true]) f) := by
  simp only [sat_iff_extension,prefix_append]
  constructor
  · rintro ⟨a,hp,hs⟩
    cases e : a w.length
    · exact .inl ⟨a,⟨hp,e⟩,hs⟩
    · exact .inr ⟨a,⟨hp,e⟩,hs⟩
  · rintro (⟨a,⟨hp,_⟩,hs⟩ | ⟨a,⟨hp,_⟩,hs⟩)
    · exact ⟨a,hp,hs⟩
    · exact ⟨a,hp,hs⟩

def assignmentBound (f : Formula) : Nat := ((formulaCode f).length-3)/2

theorem assignment_bound {f : Formula} {c : Clause} {l : Literal}
    (hc : c ∈ f) (hl : l ∈ c) : l.index<assignmentBound f := by
  have h := literal_twice_le_formula hc hl
  unfold assignmentBound
  omega

theorem full_prefix_check {f : Formula} {w : Bits}
    (len : assignmentBound f≤w.length) (h : Satisfiable (formula w f)) :
    check w f=true := by
  obtain ⟨a,hp,hs⟩ := (sat_iff_extension w f).mp h
  apply List.all_eq_true.mpr
  intro c hc
  apply (clauseOK_spec w false c).mpr
  have lt (l : Literal) (hl : l ∈ c) : l.index<w.length :=
    Nat.lt_of_lt_of_le (assignment_bound hc hl) len
  refine ⟨lt,Or.inr ?_⟩
  obtain ⟨l,hl,ha⟩ := hs c hc
  have read := List.getElem?_eq_getElem (lt l hl)
  exact ⟨l,hl,read.trans (congrArg some ((hp l.index (w[l.index]' (lt l hl)) read).symm.trans ha))⟩

end PvsNP.CNF.Residual
