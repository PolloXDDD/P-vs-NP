import PvsNP.AffineFourierFiberCount

/-! A full conditional solver: solve both sides in each interface
fiber, merge their witnesses linearly, sum disjoint counts and
retain the first satisfying original word. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open ParityProjection (words)

def firstWitness (a b : Option Bits) : Option Bits :=
  match a with
  | some w => some w
  | none => b

def addFiber (a b : Solved) : Solved :=
  ⟨a.count+b.count,firstWitness a.witness b.witness⟩

def solveFibers (triple : Bool) (p : Plan) (f g : FormCNF) : List Bits → Solved
  | [] => Solved.no
  | w::ws => addFiber (fiberResult triple p w f g) (solveFibers triple p f g ws)

theorem solve_fibers_count {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p)
    (triple : Bool) (ws : List Bits) (fit : ∀ w∈ws,w.length=pivotCount p) :
    (solveFibers triple p f g ws).count=fiberCountList p (f++g) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have h := fiber_result_correct hf hg ep triple (fit w (by simp))
    change (fiberResult triple p w f g).count+(solveFibers triple p f g ws).count=_
    rw [h.1,ih (fun v hv => fit v (by simp [hv]))]
    rfl

theorem solve_fibers_witness {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p)
    (triple : Bool) (ws : List Bits) (fit : ∀ w∈ws,w.length=pivotCount p) {a : Bits}
    (e : (solveFibers triple p f g ws).witness=some a) :
    a.length=n ∧ testForms (f++g) a=true ∧ quotientSeed p a∈ws := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    have h := fiber_result_correct hf hg ep triple (fit w (by simp))
    change firstWitness (fiberResult triple p w f g).witness (solveFibers triple p f g ws).witness=some a at e
    cases z : (fiberResult triple p w f g).witness with
    | none =>
      rw [z] at e
      obtain ⟨len,yes,mem⟩ := ih (fun v hv => fit v (by simp [hv])) e
      exact ⟨len,yes,List.mem_cons_of_mem _ mem⟩
    | some v =>
      rw [z] at e
      change some v=some a at e
      cases e
      obtain ⟨len,yes,seed⟩ := h.2.1 a z
      exact ⟨len,yes,by rw [seed]; exact List.mem_cons_self⟩

theorem solve_fibers_none {n : Nat} {p : Plan} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (ep : fiberPlan n f g=some p)
    (triple : Bool) (ws : List Bits) (fit : ∀ w∈ws,w.length=pivotCount p) :
    (solveFibers triple p f g ws).witness=none ↔ (solveFibers triple p f g ws).count=0 := by
  induction ws with
  | nil => simp [solveFibers,Solved.no]
  | cons w ws ih =>
    have h := fiber_result_correct hf hg ep triple (fit w (by simp))
    change firstWitness (fiberResult triple p w f g).witness (solveFibers triple p f g ws).witness=none ↔
      (fiberResult triple p w f g).count+(solveFibers triple p f g ws).count=0
    have q := ih (fun v hv => fit v (by simp [hv]))
    rw [Nat.add_eq_zero_iff,←h.2.2,←q]
    cases (fiberResult triple p w f g).witness <;> simp [firstWitness]

def conditionalSolve (triple : Bool) (n : Nat) (f g : FormCNF) : Solved :=
  match fiberPlan n f g with
  | none => quotientSolve triple n (f++g)
  | some p => solveFibers triple p f g (words (pivotCount p))

theorem conditional_solve_correct {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (triple : Bool) :
    (conditionalSolve triple n f g).Correct n [] (f++g) := by
  unfold conditionalSolve
  cases ep : fiberPlan n f g with
  | none => exact quotient_solve_correct (bounded_cat hf hg) triple
  | some p =>
    obtain ⟨hp,width,_,_⟩ := fiber_plan_info hf hg ep
    have fit : ∀ w∈words (pivotCount p),w.length=pivotCount p :=
      fun _ hw => ParityProjection.word_length hw
    refine ⟨?_,?_,solve_fibers_none hf hg ep triple _ fit⟩
    · rw [solve_fibers_count hf hg ep triple _ fit,fiber_sum_count hp width (bounded_cat hf hg)]
    · intro a e
      obtain ⟨len,yes,_⟩ := solve_fibers_witness hf hg ep triple _ fit e
      exact ⟨len,rfl,yes⟩

/-- Exactly the number of interface branches visited by the full
conditional solver, before charging either local subsolver. -/
def fiberBranches (n : Nat) (f g : FormCNF) : Nat :=
  match fiberPlan n f g with
  | none => 0
  | some p => (words (pivotCount p)).length

theorem fiber_branches_exact {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) :
    fiberBranches n f g=2^cutRank n [] f g := by
  obtain ⟨p,e⟩ := fiber_plan_exists hf hg
  obtain ⟨_,_,rank,_⟩ := fiber_plan_info hf hg e
  simp [fiberBranches,e,ParityProjection.words_length,rank]

end PvsNP.CNF.Affine.Fourier
