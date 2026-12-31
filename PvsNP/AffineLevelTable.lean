import PvsNP.AffineHigherWitness

/-! A shared bottom-up table avoids recursively regenerating lower
intersection levels. Every output row is exactly the indexed level
defined by the specification. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union

def levelList (n : Nat) (es : Events) (i : Nat) : Nat → List Events
  | 0 => []
  | d+1 => level n es i::levelList n es (i+1) d

def extendTable (n : Nat) (s : Space) (prev : Events) : List Events → List Events
  | [] => []
  | cs::rest => (restrict n s prev++cs)::extendTable n s cs rest

theorem extend_table_exact (n : Nat) (s : Space) (es : Events) (i d : Nat) :
    extendTable n s (level n es i) (levelList n es (i+1) d)=
      levelList n (s::es) (i+1) d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    change (restrict n s (level n es i)++level n es (i+1))::
      extendTable n s (level n es (i+1)) (levelList n es (i+1+1) d)=
      level n (s::es) (i+1)::levelList n (s::es) (i+1+1) d
    rw [ih]
    rfl

def levelTable (n depth : Nat) : Events → List Events
  | [] => List.replicate depth []
  | s::es =>
    match levelTable n depth es with
    | [] => []
    | first::rest => (s::first)::extendTable n s first rest

theorem empty_levels (n i d : Nat) : levelList n [] i d=List.replicate d [] := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [levelList,List.replicate_succ,level,ih]

theorem level_table_exact (n depth : Nat) (es : Events) :
    levelTable n depth es=levelList n es 0 depth := by
  induction es with
  | nil => exact (empty_levels n 0 depth).symm
  | cons s es ih =>
    rw [levelTable,ih]
    cases depth with
    | zero => rfl
    | succ d =>
      change (s::level n es 0)::extendTable n s (level n es 0) (levelList n es 1 d)=
        level n (s::es) 0::levelList n (s::es) 1 d
      rw [extend_table_exact,level_one]
      rfl

theorem level_list_length (n : Nat) (es : Events) (i d : Nat) :
    (levelList n es i d).length=d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [levelList,ih]

theorem level_table_length (n d : Nat) (es : Events) : (levelTable n d es).length=d := by
  rw [level_table_exact,level_list_length]

theorem level_list_snoc (n : Nat) (es : Events) (i d : Nat) :
    levelList n es i (d+1)=levelList n es i d++[level n es (i+d)] := by
  induction d generalizing i with
  | zero => simp [levelList]
  | succ d ih =>
    change level n es i::levelList n es (i+1) (d+1)=
      (level n es i::levelList n es (i+1) d)++[level n es (i+(d+1))]
    rw [ih]
    have e : i+1+d=i+(d+1) := by omega
    rw [e]
    rfl

def collectLevels (i : Nat) (p : Events × Events) : List Events → Events × Events
  | [] => p
  | es::rest => collectLevels (i+1)
      (if i%2=0 then (p.1++es,p.2) else (p.1,p.2++es)) rest

theorem collect_append (i : Nat) (p : Events × Events) (xs ys : List Events) :
    collectLevels i p (xs++ys)=collectLevels (i+xs.length) (collectLevels i p xs) ys := by
  induction xs generalizing i p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,collectLevels,ih,collectLevels]
    have e : i+1+xs.length=i+(x::xs).length := by simp; omega
    rw [e]

theorem collect_spec (n : Nat) (es : Events) (d : Nat) :
    collectLevels 0 ([],[]) (levelList n es 0 d)=signedLevels n es d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [level_list_snoc,collect_append,level_list_length,ih,Nat.zero_add]
    rfl

/-- Compute one extra level to determine whether the partial sum is
exact. The same table is shared by both signs. -/
def tableSummary (n d : Nat) (es : Events) : (Events × Events) × Bool :=
  let t := levelTable n (d+1) es
  (collectLevels 0 ([],[]) (t.take d),(t[d]?.getD []).isEmpty)

theorem level_list_take (n : Nat) (es : Events) (i d : Nat) :
    (levelList n es i (d+1)).take d=levelList n es i d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    change level n es i::(levelList n es (i+1) (d+1)).take d=level n es i::levelList n es (i+1) d
    rw [ih]

theorem level_list_last (n : Nat) (es : Events) (i d : Nat) :
    (levelList n es i (d+1))[d]?=some (level n es (i+d)) := by
  induction d generalizing i with
  | zero => simp [levelList]
  | succ d ih =>
    change (levelList n es (i+1) (d+1))[d]?=some (level n es (i+(d+1)))
    rw [ih]
    have e : i+1+d=i+(d+1) := by omega
    rw [e]

theorem table_summary_exact (n d : Nat) (es : Events) :
    tableSummary n d es=(signedLevels n es d,(level n es d).isEmpty) := by
  unfold tableSummary
  rw [level_table_exact]
  dsimp only
  rw [level_list_take,collect_spec,level_list_last,Nat.zero_add]
  rfl

def fastHigherTest (n k : Nat) (p : Problem) : Option Bool :=
  let s := tableSummary n k p.2
  let pos := mass s.1.1
  let neg := mass s.1.2
  let base := 2^p.1.key.free+neg
  if (k%2==1 || s.2) && pos<base then some true
  else if (k%2==0 || s.2) && base≤pos then some false
  else none

theorem fast_higher_test_exact (n k : Nat) (p : Problem) :
    fastHigherTest n k p=higherTest n k p := by
  unfold fastHigherTest
  rw [table_summary_exact]
  rfl

def fastHigherCount (n k : Nat) (p : Problem) : Option Nat :=
  let s := tableSummary n k p.2
  if s.2 then some (2^p.1.key.free+mass s.1.2-mass s.1.1) else none

theorem fast_higher_count_exact (n k : Nat) (p : Problem) :
    fastHigherCount n k p=higherCount n k p := by
  unfold fastHigherCount
  rw [table_summary_exact]
  rfl

def fastHigherWitness (n k : Nat) (p : Problem) : Option Bits :=
  let s := tableSummary n k p.2
  if k>0 && (k%2==1 || s.2) then
    chargedWitness n p.1.key.free ⟨(p.1,s.1.1),s.1.2⟩
  else none

theorem fast_higher_witness_exact (n k : Nat) (p : Problem) :
    fastHigherWitness n k p=higherWitness n k p := by
  unfold fastHigherWitness
  rw [table_summary_exact]
  rfl

end PvsNP.CNF.Affine.Union

namespace PvsNP.CNF.Affine.Union

def fastHigherDecision (n k : Nat) (rs : System) (f : FormCNF) : Bool :=
  match prepare n rs f with
  | none => false
  | some p =>
    match fastHigherTest n k p with
    | some b => b
    | none => fusedOrderedCount n p.1.basis (clauses p.2)>0

theorem fast_higher_decision_exact {n k : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    fastHigherDecision n k rs f=true ↔ countForms n rs f>0 := by
  unfold fastHigherDecision
  have e := higher_decision_exact (k:=k) hr hf
  unfold higherDecision at e
  cases ep : prepare n rs f
  · rw [ep] at e
    exact e
  · rw [ep] at e
    next p =>
      change (match fastHigherTest n k p with
        | some b => b
        | none => Decidable.decide (fusedOrderedCount n p.1.basis (clauses p.2)>0))=true ↔ _
      rw [fast_higher_test_exact]
      exact e

theorem all_levels_exact {n : Nat} {es : Events} (he : Valid n es) :
    level n es es.length=[] :=
  (level_empty_iff he _).mpr fun a _ => multiplicity_length es a

theorem full_higher_decision {n : Nat} {p : Problem} (hp : p.Valid n) :
    (fastHigherTest n p.2.length p).isSome=true := by
  rw [fast_higher_test_exact]
  exact higher_test_complete (all_levels_exact hp.2)

end PvsNP.CNF.Affine.Union
