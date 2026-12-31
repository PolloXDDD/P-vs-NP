import PvsNP.AffineFourierPrepared

/-! Collect repeated-literal unit clauses before normalizing all
forbidden spaces. One Gaussian pass can remove many degrees of
freedom before any pair or triple search. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

def unitOf : List FormLiteral → Option Row
  | [] => none
  | l::ls =>
    if ls.all (· == l) then some (l.1.1,Bool.xor l.1.2 l.2) else none

def unitRows (f : FormCNF) : System := f.filterMap unitOf

theorem literal_row_test (l : FormLiteral) (a : Bits) :
    rowTest (l.1.1,Bool.xor l.1.2 l.2) a=(evalForm l.1 a==l.2) := by
  unfold rowTest evalForm
  cases l.1.2 <;> cases l.2 <;> cases dot l.1.1 a <;> rfl

theorem unit_of_exact {c : List FormLiteral} {r : Row} (e : unitOf c=some r) (a : Bits) :
    rowTest r a=formClauseTest c a := by
  cases c with
  | nil => contradiction
  | cons l ls =>
    simp only [unitOf] at e
    split at e
    next yes =>
      cases e
      rw [literal_row_test]
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h
        exact List.any_eq_true.mpr ⟨l,by simp,h⟩
      · intro h
        obtain ⟨u,hu,ok⟩ := List.any_eq_true.mp h
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ok
        · have eq := beq_iff_eq.mp (List.all_eq_true.mp yes u hu)
          subst u
          exact ok
    next no => contradiction

theorem unit_of_bound {n : Nat} {c : List FormLiteral} {r : Row}
    (h : ∀ l∈c,l.1.1.length≤n) (e : unitOf c=some r) : r.1.length≤n := by
  cases c with
  | nil => contradiction
  | cons l ls =>
    simp only [unitOf] at e
    split at e
    · cases e
      exact h l (by simp)
    · contradiction

theorem unit_rows_bound {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    Bounded n (unitRows f) := by
  intro r hr
  obtain ⟨c,hc,e⟩ := List.mem_filterMap.mp hr
  exact unit_of_bound (hf c hc) e

theorem unit_rows_implied {f : FormCNF} {a : Bits} (h : testForms f a=true) :
    systemTest (unitRows f) a=true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨c,hc,e⟩ := List.mem_filterMap.mp hr
  rw [unit_of_exact e]
  exact List.all_eq_true.mp h c hc

theorem unit_extend_exact (rs : System) (f : FormCNF) (a : Bits) :
    (systemTest (rs++unitRows f) a && testForms f a)=
      (systemTest rs a && testForms f a) := by
  rw [system_append]
  cases e : testForms f a
  · simp
  · simp [unit_rows_implied e]

def unitBase (n : Nat) (rs : System) (f : FormCNF) : Option Space :=
  normalizeSpace n (rs++unitRows f)

def unitRebase (n : Nat) (rs : System) (f : FormCNF) : Option Rebased :=
  (unitBase n rs f).map fun s =>
    ⟨s,reducedFormula s.key.free (pullFormula s f)⟩

theorem unit_base_none {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (e : unitBase n rs f=none)
    {a : Bits} (len : a.length=n) :
    (systemTest rs a && testForms f a)=false := by
  have no : systemTest (rs++unitRows f) a=false := Bool.eq_false_iff.mpr
    (fun h => normalize_space_none (bounded_append hr (unit_rows_bound hf)) e a len
      ((system_test_exact _ _).mp h))
  rw [←unit_extend_exact rs f a,no]
  rfl

theorem unit_base_info {n : Nat} {rs : System} {f : FormCNF} {s : Space}
    (hr : Bounded n rs) (hf : FormBounded n f) (e : unitBase n rs f=some s) :
    s.Valid n ∧ ∀ a : Bits,a.length=n →
      (systemTest s.basis a && testForms f a)=(systemTest rs a && testForms f a) := by
  obtain ⟨hv,eq,_⟩ := normalize_space_valid (bounded_append hr (unit_rows_bound hf)) e
  refine ⟨hv,?_⟩
  intro a len
  have same : systemTest s.basis a=systemTest (rs++unitRows f) a :=
    Bool.eq_iff_iff.mpr (by simp only [system_test_exact]; exact eq a len)
  rw [same,unit_extend_exact]

theorem unit_rebase_info {n : Nat} {rs : System} {f : FormCNF} {r : Rebased}
    (hr : Bounded n rs) (hf : FormBounded n f) (e : unitRebase n rs f=some r) :
    r.Valid n ∧
      (∀ w : Bits,w.length=r.base.key.free →
        testForms r.formula w=(systemTest rs (r.base.key.run w) && testForms f (r.base.key.run w))) ∧
      ∀ a : Bits,a.length=n → systemTest rs a=true → testForms f a=true →
        ∃ w,w.length=r.base.key.free ∧ r.base.key.run w=a ∧ testForms r.formula w=true := by
  unfold unitRebase at e
  cases eb : unitBase n rs f with
  | none => simp [eb] at e
  | some s =>
    simp only [eb,Option.map_some,Option.some.injEq] at e
    subst r
    obtain ⟨hv,eq⟩ := unit_base_info hr hf eb
    refine ⟨⟨hv,reduced_formula_bounded (pull_formula_bounded hv _)⟩,?_,?_⟩
    · intro w wl
      rw [reduced_formula_exact (pull_formula_bounded hv _) wl,pull_formula_exact]
      have ⟨len,m⟩ := key_run_model hv w wl
      have h := eq _ len
      rw [(system_test_exact _ _).mpr m,Bool.true_and] at h
      exact h
    · intro a len hm ht
      have h := eq a len
      rw [hm,ht] at h
      have yes := (Bool.and_eq_true_iff.mp h).1
      obtain ⟨w,wl,run⟩ := space_covers hv len ((system_test_exact _ _).mp yes)
      exact ⟨w,wl,run,by rw [reduced_formula_exact (pull_formula_bounded hv _) wl,pull_formula_exact,run,ht]⟩

theorem unit_rebase_count {n : Nat} {rs : System} {f : FormCNF} {r : Rebased}
    (hr : Bounded n rs) (hf : FormBounded n f) (e : unitRebase n rs f=some r) :
    countForms r.base.key.free [] r.formula=countForms n rs f := by
  unfold unitRebase at e
  cases eb : unitBase n rs f with
  | none => simp [eb] at e
  | some s =>
    simp only [eb,Option.map_some,Option.some.injEq] at e
    subst r
    obtain ⟨hv,eq⟩ := unit_base_info hr hf eb
    change countForms s.key.free [] (reducedFormula s.key.free (pullFormula s f))=_
    rw [reduced_formula_count (pull_formula_bounded hv _),pull_count_exact hv hf,
      count_forms_exact hv.1 hf,count_forms_exact hr hf]
    apply congrArg List.length
    apply List.filter_congr
    intro a ha
    exact eq a (ParityProjection.word_length ha)

end PvsNP.CNF.Affine.Fourier
