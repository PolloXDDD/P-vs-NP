import PvsNP.AffineFourierFreeTail

/-! The semantic solver composes two exact seed maps, evaluates the
remaining scalar once, then extracts a witness along one count-guided
path. Every returned assignment is in the original coordinates. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

structure Solved where
  count : Nat
  witness : Option Bits
  deriving Repr

def Solved.no : Solved := ⟨0,none⟩

def Solved.lift (s : Space) (z : Solved) : Solved :=
  ⟨z.count,z.witness.map s.key.run⟩

def Solved.Correct (n : Nat) (rs : System) (f : FormCNF) (z : Solved) : Prop :=
  z.count=countForms n rs f ∧
    (∀ w,z.witness=some w → w.length=n ∧ systemTest rs w=true ∧ testForms f w=true) ∧
    (z.witness=none ↔ z.count=0)

def solveCore (n : Nat) (f : FormCNF) : Solved :=
  let k := (treeCount n (primalGreedyTree n f)).toNat
  ⟨k,if k>0 then some (chooseFast n f) else none⟩

theorem solve_core_correct {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    (solveCore n f).Correct n [] f := by
  unfold solveCore
  rw [primal_greedy_count hf]
  simp only [choose_fast_exact]
  change (Solved.mk (countForms n [] f) _).Correct n [] f
  refine ⟨rfl,?_,?_⟩
  · intro w h
    split at h
    next pos =>
      cases h
      exact ⟨choose_seed_length n f,rfl,choose_seed_sound hf pos⟩
    next no => contradiction
  · change (if countForms n [] f>0 then some (chooseSeed n f) else none)=none ↔ countForms n [] f=0
    by_cases h : 0<countForms n [] f
    · simp [h,Nat.ne_of_gt h]
    · have eq : countForms n [] f=0 := by omega
      simp [eq]

theorem lift_correct {n : Nat} {rs : System} {f : FormCNF} {r : Rebased} {z : Solved}
    (hc : z.Correct r.base.key.free [] r.formula)
    (count : countForms r.base.key.free [] r.formula=countForms n rs f)
    (hv : r.Valid n)
    (pred : ∀ w : Bits,w.length=r.base.key.free →
      testForms r.formula w=(systemTest rs (r.base.key.run w) && testForms f (r.base.key.run w))) :
    (z.lift r.base).Correct n rs f := by
  refine ⟨hc.1.trans count,?_,?_⟩
  · intro a h
    change z.witness.map r.base.key.run=some a at h
    cases e : z.witness with
    | none => simp [e] at h
    | some w =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst a
      obtain ⟨len,_,yes⟩ := hc.2.1 w e
      have eq := pred w len
      rw [yes] at eq
      exact ⟨(key_run_model hv.1 w len).1,Bool.and_eq_true_iff.mp eq.symm⟩
  · change z.witness.map r.base.key.run=none ↔ z.count=0
    cases e : z.witness with
    | none => simpa [e] using hc.2.2
    | some w => simpa [e] using hc.2.2

theorem no_correct {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f)
    (no : ∀ a : Bits,a.length=n → (systemTest rs a && testForms f a)=false) :
    Solved.no.Correct n rs f := by
  have e : countForms n rs f=0 := by
    rw [count_forms_exact hr hf]
    have nil : accepted n rs f=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hw,yes⟩ := List.mem_filter.mp ha
      have h := no a (ParityProjection.word_length hw)
      rw [yes] at h
      contradiction
    simp [nil]
  exact ⟨e.symm,by intro w h; contradiction,by simp [Solved.no]⟩

def solvePrepared (triple : Bool) (n : Nat) (rs : System) (f : FormCNF) : Solved :=
  match prepareRebased triple n rs f with
  | none => Solved.no
  | some r => (solveCore r.base.key.free r.formula).lift r.base

theorem solve_prepared_correct {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (triple : Bool) :
    (solvePrepared triple n rs f).Correct n rs f := by
  unfold solvePrepared
  cases e : prepareRebased triple n rs f with
  | none => exact no_correct hr hf (fun a len => prepared_rebased_none hr hf e a len)
  | some r =>
    obtain ⟨hv,pred,_⟩ := prepared_rebased_info hr hf e
    exact lift_correct (solve_core_correct hv.2) (prepared_rebased_count hr hf e) hv pred

def semanticSolve (triple : Bool) (n : Nat) (rs : System) (f : FormCNF) : Solved :=
  match unitRebase n rs f with
  | none => Solved.no
  | some r => (solvePrepared triple r.base.key.free [] r.formula).lift r.base

theorem semantic_solve_correct {n : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) (triple : Bool) :
    (semanticSolve triple n rs f).Correct n rs f := by
  unfold semanticSolve
  cases e : unitRebase n rs f with
  | none =>
    have eb : unitBase n rs f=none := by
      unfold unitRebase at e
      cases h : unitBase n rs f
      · rfl
      · simp [h] at e
    exact no_correct hr hf (fun a len => unit_base_none hr hf eb len)
  | some r =>
    obtain ⟨hv,pred,_⟩ := unit_rebase_info hr hf e
    exact lift_correct (solve_prepared_correct (by intro r h; contradiction) hv.2 triple)
      (unit_rebase_count hr hf e) hv pred

theorem semantic_dense (n : Nat) (triple : Bool) :
    (semanticSolve triple n [] (allEdges (unitSeeds n))).count=1 ∧
    (semanticSolve triple n [] (allEdges (unitSeeds n))).witness=some (List.replicate n false) := by
  have hf : FormBounded n (allEdges (unitSeeds n)) :=
    coordinate_formula_bounded (dense_coordinate (fun _ h => h))
  obtain ⟨hc,hw,hn⟩ := semantic_solve_correct (rs:=[]) (by intro r h; contradiction) hf triple
  rw [dense_count_one] at hc
  refine ⟨hc,?_⟩
  cases e : (semanticSolve triple n [] (allEdges (unitSeeds n))).witness with
  | none =>
    have zero := hn.mp e
    rw [hc] at zero
    contradiction
  | some w =>
    obtain ⟨len,_,m⟩ := hw w e
    rw [(dense_test_exact len).mp m]

end PvsNP.CNF.Affine.Fourier
