import PvsNP.AffineEventDominance

/-! A family with a certified constant projected frontier: when a
unit clause is consumed and its coordinate expires, the two signed
spaces project to the same full space with weights 2 and -1. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Frontier

def freePlan : Nat → Plan
  | 0 => .done
  | n+1 => .free (freePlan n)

theorem free_plan_count (n : Nat) : (freePlan n).freeCount=n := by
  induction n <;> simp_all [freePlan,Plan.freeCount]

theorem free_plan_basis (n : Nat) : (freePlan n).basis=[] := by
  induction n <;> simp_all [freePlan,Plan.basis]

theorem build_empty (n : Nat) : buildPlan n []=some (freePlan n) := by
  induction n <;> simp_all [buildPlan,select,reduce,freePlan]

theorem build_zero_row (n : Nat) : buildPlan n [([],false)]=some (freePlan n) := by
  induction n <;> simp_all [buildPlan,select,head,reduce,tail,freePlan]

def fullSpace (n : Nat) : Space := ⟨signature (freePlan n),[]⟩

theorem normalize_empty (n : Nat) : normalizeSpace n []=some (fullSpace n) := by
  simp [normalizeSpace,build_empty,fullSpace,free_plan_basis]

theorem normalize_zero_row (n : Nat) :
    normalizeSpace n [([],false)]=some (fullSpace n) := by
  simp [normalizeSpace,build_zero_row,fullSpace,free_plan_basis]

def fixedSpace (n : Nat) : Space :=
  ⟨signature (.pivot ([true],false) (freePlan n)),[([true],false)]⟩

theorem build_first_false (n : Nat) :
    buildPlan (n+1) [([true],false)]=some (.pivot ([true],false) (freePlan n)) := by
  simp only [buildPlan]
  have es : select [([true],false)]=some ([true],false) := rfl
  rw [es]
  have er : reduce [([true],false)] (some ([true],false))=[([],false)] := by
    -- XOR of a pivot with itself retains one zero coefficient after addition,
    -- and removing its head gives the empty zero row.
    rfl
  rw [er,build_zero_row]
  rfl

theorem normalize_first_false (n : Nat) :
    normalizeSpace (n+1) [([true],false)]=some (fixedSpace n) := by
  simp [normalizeSpace,build_first_false,fixedSpace,Plan.basis,free_plan_basis]

theorem full_space_valid (n : Nat) : (fullSpace n).Valid n :=
  (normalize_space_valid (by simp [Bounded]) (normalize_empty n)).1

theorem fixed_space_valid (n : Nat) : (fixedSpace n).Valid (n+1) :=
  (normalize_space_valid (by simp [Bounded]) (normalize_first_false n)).1

theorem full_fixed_distinct (n : Nat) :
    (fullSpace (n+1)).key≠(fixedSpace n).key := by
  intro eq
  have e := congrArg Key.free eq
  change (freePlan (n+1)).freeCount=(freePlan n).freeCount at e
  simp [free_plan_count] at e

theorem full_row_unknown (n : Nat) :
    impliedRow (fullSpace (n+1)) ([true],false)=false ∧
      refutedRow (fullSpace (n+1)) ([true],false)=false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro yes
    have h := (implied_row_iff (full_space_valid (n+1))).mp yes
      (true::List.replicate n false) (by simp) (by simp [fullSpace,Model])
    simp [Holds,dot] at h
  · apply Bool.eq_false_iff.mpr
    intro yes
    have h := (refuted_row_iff (full_space_valid (n+1))).mp yes
      (false::List.replicate n false) (by simp) (by simp [fullSpace,Model])
    exact h (by simp [Holds,dot])

def firstUnit : List FormLiteral := [(([true],false),true)]

theorem initial_full (n : Nat) : initial n []=[(fullSpace n,1)] := by
  simp [initial,normalize_empty]

theorem step_first_unit (n : Nat) :
    step (n+1) firstUnit (initial (n+1) [])=
      [(fullSpace (n+1),1),(fixedSpace n,-1)] ∨
    step (n+1) firstUnit (initial (n+1) [])=
      [(fixedSpace n,-1),(fullSpace (n+1),1)] := by
  have f : falseRows firstUnit=[([true],false)] := rfl
  have inter : intersect (n+1) (fullSpace (n+1)) [([true],false)]=some (fixedSpace n) := by
    have h := full_row_unknown n
    simp only [intersect,List.all_cons,List.all_nil,Bool.and_true,List.any_cons,List.any_nil,Bool.or_false,h.1,h.2,Bool.false_eq_true,ite_false]
    exact normalize_first_false n
  have ne := full_fixed_distinct n
  simp [step,expand,initial_full,f,branch,inter,compact,consolidate,insert,nonzero,Ne.symm ne]

theorem project_unit_state (n : Nat) :
    project n (step (n+1) firstUnit (initial (n+1) []))=initial n [] := by
  have p1 : projectEntry n (fullSpace (n+1),1)=[(fullSpace n,2)] := by
    simp [projectEntry,fullSpace,select,reduce,normalize_empty,fiber]
  have p2 : projectEntry n (fixedSpace n,-1)=[(fullSpace n,-1)] := by
    have es : select [([true],false)]=some ([true],false) := rfl
    have er : reduce [([true],false)] (some ([true],false))=[([],false)] := rfl
    change (match normalizeSpace n (reduce [([true],false)] (select [([true],false)])) with
      | none => []
      | some s => [(s,(-1:Int)*fiber [([true],false)])])=[(fullSpace n,-1)]
    rw [es,er,normalize_zero_row]
    simp [fiber,es]
  rcases step_first_unit n with h | h
  · rw [h]
    simp [project,p1,p2,compact,consolidate,insert,nonzero,initial_full]
  · rw [h]
    simp [project,p1,p2,compact,consolidate,insert,nonzero,initial_full]

theorem unit_peak_two (n : Nat) : (step (n+1) firstUnit (initial (n+1) [])).length=2 := by
  rcases step_first_unit n with h | h <;> rw [h] <;> rfl

/-- The consume/expire process carries the actual projected state
into the next dimension, rather than restarting the frontier. -/
def unitTrace : Nat → State → List State
  | 0,s => [s]
  | n+1,s =>
    let t := step (n+1) firstUnit s
    s::t::unitTrace n (project n t)

theorem unit_trace_peak (n : Nat) :
    ∀ s∈unitTrace n (initial n []),s.length≤2 := by
  induction n with
  | zero =>
    intro s hs
    have e : s=initial 0 [] := by simpa [unitTrace] using hs
    subst s
    simp [initial_full]
  | succ n ih =>
    intro s hs
    simp only [unitTrace,List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · simp [initial_full]
    · rw [unit_peak_two]; exact Nat.le_refl _
    · rw [project_unit_state] at hs
      exact ih s hs

theorem unit_trace_final (n : Nat) :
    (unitTrace n (initial n [])).getLast?=some (initial 0 []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unitTrace,project_unit_state]
    simp [List.getLast?_cons,ih]

end PvsNP.CNF.Affine.Frontier
