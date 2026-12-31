import PvsNP.AffineFourierRebase

/-! Combine exact affine union inference with spectral contraction
in the free coordinates of the inferred base. Re-normalization of
the pulled clauses removes equations made constant by substitution. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

structure Rebased where
  base : Space
  formula : FormCNF
  deriving Repr

def Rebased.Valid (n : Nat) (r : Rebased) : Prop :=
  r.base.Valid n ∧ FormBounded r.base.key.free r.formula

def rebaseProblem (p : Union.Problem) : Rebased :=
  ⟨p.1,reducedFormula p.1.key.free (pullFormula p.1 (Union.clauses p.2))⟩

theorem rebase_valid {n : Nat} {p : Union.Problem} (hp : p.Valid n) :
    (rebaseProblem p).Valid n :=
  ⟨hp.1,reduced_formula_bounded (pull_formula_bounded hp.1 _)⟩

theorem rebase_predicate {n : Nat} {p : Union.Problem} (hp : p.Valid n)
    {w : Bits} (hw : w.length=p.1.key.free) :
    testForms (rebaseProblem p).formula w=Union.allowed p (p.1.key.run w) := by
  unfold rebaseProblem
  rw [reduced_formula_exact (pull_formula_bounded hp.1 _) hw,pull_formula_exact,
    Union.clauses_exact]
  have h := (system_test_exact _ _).mpr (key_run_model hp.1 w hw).2
  simp [Union.allowed,h]

theorem rebase_models {n : Nat} {p : Union.Problem} (hp : p.Valid n) :
    countForms (rebaseProblem p).base.key.free [] (rebaseProblem p).formula=
      countForms n p.1.basis (Union.clauses p.2) := by
  unfold rebaseProblem
  rw [reduced_formula_count (pull_formula_bounded hp.1 _),pull_count_exact hp.1 (Union.clauses_bounded hp.2)]

def prepareRebased (triple : Bool) (n : Nat) (rs : System) (f : FormCNF) : Option Rebased :=
  (if triple then Union.Triple.prepareTriple n rs f else Union.prepare n rs f).map rebaseProblem

def preparedProblem (triple : Bool) (n : Nat) (rs : System) (f : FormCNF) : Option Union.Problem :=
  if triple then Union.Triple.prepareTriple n rs f else Union.prepare n rs f

theorem prepared_problem_info {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (triple : Bool) :
    Union.ResultValid n (preparedProblem triple n rs f) ∧
    ∀ a : Bits,a.length=n →
      Union.result (preparedProblem triple n rs f) a=(systemTest rs a && testForms f a) := by
  cases triple
  · exact ⟨(Union.prepare_info hr hf).1,(Union.prepare_info hr hf).2.2⟩
  · exact Union.Triple.prepare_triple_info hr hf

theorem prepared_rebased_info {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) {triple : Bool} {r : Rebased}
    (e : prepareRebased triple n rs f=some r) :
    r.Valid n ∧ (∀ w : Bits,w.length=r.base.key.free →
      testForms r.formula w=(systemTest rs (r.base.key.run w) && testForms f (r.base.key.run w))) ∧
      ∀ a : Bits,a.length=n → systemTest rs a=true → testForms f a=true →
        ∃ w,w.length=r.base.key.free ∧ r.base.key.run w=a ∧ testForms r.formula w=true := by
  change (preparedProblem triple n rs f).map rebaseProblem=some r at e
  obtain ⟨hv,hex⟩ := prepared_problem_info hr hf triple
  cases ep : preparedProblem triple n rs f with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    subst r
    have hp := hv p ep
    refine ⟨rebase_valid hp,?_,?_⟩
    · intro w hw
      rw [rebase_predicate hp hw]
      have h := hex (p.1.key.run w) (key_run_model hp.1 w hw).1
      rwa [ep] at h
    · intro a len hs ht
      have h := hex a len
      rw [ep,hs,ht] at h
      change (systemTest p.1.basis a && !Union.hit p.2 a)=true at h
      obtain ⟨m,no⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨w,wl,run⟩ := space_covers hp.1 len ((system_test_exact _ _).mp m)
      exact ⟨w,wl,run,by rw [rebase_predicate hp wl]; change Union.allowed p (p.1.key.run w)=true; rw [run]; exact h⟩

theorem prepared_rebased_none {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) {triple : Bool}
    (e : prepareRebased triple n rs f=none) :
    ∀ a : Bits,a.length=n → (systemTest rs a && testForms f a)=false := by
  obtain ⟨hv,hex⟩ := prepared_problem_info hr hf triple
  change (preparedProblem triple n rs f).map rebaseProblem=none at e
  cases ep : preparedProblem triple n rs f with
  | none =>
    intro a len
    have h := hex a len
    rw [ep] at h
    exact h.symm
  | some p => simp [ep] at e

theorem prepared_rebased_count {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) {triple : Bool} {r : Rebased}
    (e : prepareRebased triple n rs f=some r) :
    countForms r.base.key.free [] r.formula=countForms n rs f := by
  change (preparedProblem triple n rs f).map rebaseProblem=some r at e
  obtain ⟨hv,hex⟩ := prepared_problem_info hr hf triple
  cases ep : preparedProblem triple n rs f with
  | none => simp [ep] at e
  | some p =>
    simp only [ep,Option.map_some,Option.some.injEq] at e
    subst r
    have hp := hv p ep
    rw [rebase_models hp,count_forms_exact hp.1.1 (Union.clauses_bounded hp.2),count_forms_exact hr hf]
    apply congrArg List.length
    apply List.filter_congr
    intro a ha
    have h := hex a (ParityProjection.word_length ha)
    rw [ep] at h
    change Union.allowed p a=_ at h
    rw [Union.allowed,←Union.clauses_exact] at h
    exact h

def preparedTreeCount (triple : Bool) (n : Nat) (rs : System) (f : FormCNF) : Int :=
  match prepareRebased triple n rs f with
  | none => 0
  | some r => treeCount r.base.key.free (primalGreedyTree r.base.key.free r.formula)

theorem prepared_tree_count {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (triple : Bool) :
    preparedTreeCount triple n rs f=Int.ofNat (countForms n rs f) := by
  unfold preparedTreeCount
  cases e : prepareRebased triple n rs f with
  | none =>
    rw [count_forms_exact hr hf]
    have ee : accepted n rs f=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hw,ok⟩ := List.mem_filter.mp ha
      have h := prepared_rebased_none hr hf e a (ParityProjection.word_length hw)
      rw [ok] at h
      contradiction
    simp [ee]
  | some r =>
    change treeCount r.base.key.free (primalGreedyTree r.base.key.free r.formula)=Int.ofNat (countForms n rs f)
    rw [primal_greedy_count (prepared_rebased_info hr hf e).1.2,prepared_rebased_count hr hf e]

end PvsNP.CNF.Affine.Fourier
