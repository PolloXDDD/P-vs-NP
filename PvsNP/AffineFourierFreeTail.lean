import PvsNP.AffineFourierSeedWitness

/-! An unconstrained suffix needs no more count queries. Preserve the
exact old witness, choosing zero for all remaining free variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem empty_count (n : Nat) : countForms n [] []=2^n := by
  rw [count_forms_exact (by intro r h; contradiction) (by intro c hc; contradiction)]
  simp only [accepted,systemTest,testForms,List.all_nil,Bool.and_self]
  rw [List.filter_eq_self.mpr (by intro a h; rfl),ParityProjection.words_length]

theorem empty_branch (n : Nat) (b : Bool) : branchFormula n b []=[] := rfl

theorem choose_empty (n : Nat) : chooseSeed n []=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chooseSeed,empty_branch,cached_count_exact (by intro r h; contradiction)
      (by intro c hc; contradiction),empty_count]
    simp [ih,List.replicate_succ]
    exact Int.pow_pos (by decide)

def chooseFast : Nat → FormCNF → Bits
  | n,[] => List.replicate n false
  | 0,_ => []
  | n+1,c::f =>
    let a := branchFormula n false (c::f)
    if cachedCount n [] a>0 then false::chooseFast n a
    else true::chooseFast n (branchFormula n true (c::f))

theorem choose_fast_exact (n : Nat) (f : FormCNF) :
    chooseFast n f=chooseSeed n f := by
  induction n generalizing f with
  | zero => cases f <;> rfl
  | succ n ih =>
    cases f with
    | nil => exact (choose_empty (n+1)).symm
    | cons c f =>
      simp only [chooseFast,chooseSeed]
      split <;> rw [ih]

def fastQueries : Nat → FormCNF → Nat
  | _,[] => 0
  | 0,_ => 0
  | n+1,c::f =>
    let a := branchFormula n false (c::f)
    1+if cachedCount n [] a>0 then fastQueries n a
    else fastQueries n (branchFormula n true (c::f))

theorem fast_queries_bound (n : Nat) (f : FormCNF) : fastQueries n f≤n := by
  induction n generalizing f with
  | zero => cases f <;> exact Nat.zero_le _
  | succ n ih =>
    cases f with
    | nil => exact Nat.zero_le _
    | cons c f =>
      simp only [fastQueries]
      split
      · have h := ih (branchFormula n false (c::f)); omega
      · have h := ih (branchFormula n true (c::f)); omega

end PvsNP.CNF.Affine.Fourier
