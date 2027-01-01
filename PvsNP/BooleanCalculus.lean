import PvsNP.BooleanDegreeSystem
import PvsNP.ResolutionAlgebra

/-! An independently replayable degree-capped Boolean polynomial calculus.
Every line is reduced modulo two and square-free multiplication uses Boolean
support union. A line may reuse earlier derived lines, unlike the static
degree system. No external solver or claimed polynomial is trusted. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus
open Degree
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def reduce (p : Poly) : Poly :=
  ((merge p).filter fun t => odd t.2).map fun t => (t.1,1)

theorem odd_reduce_list (a : Bits) (p : Poly) :
    odd (eval a (((p.filter fun t => odd t.2).map fun t => (t.1,1))))=odd (eval a p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rw [eval,odd_add,odd_mul]
    unfold List.filter
    cases c : odd t.2 <;> cases b : contained t.1 a <;>
      simp [b,indicator,eval,odd_add,ih,odd_zero,odd_one]

theorem odd_reduce (a : Bits) (p : Poly) : odd (eval a (reduce p))=odd (eval a p) := by
  rw [reduce,odd_reduce_list,eval_merge]

theorem fits_reduce {n : Nat} {p : Poly} (h : Fits n p) : Fits n (reduce p) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨v,hv,e⟩ := merge_key (List.mem_filter.mp hu).1
  rw [e,h v hv]

def degreeOK (n d : Nat) (p : Poly) : Bool :=
  p.all fun t => t.1.length==n && weight t.1≤d

theorem degreeOK_fits {n d : Nat} {p : Poly} (h : degreeOK n d p=true) : Fits n p := by
  intro t ht
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t ht)).1

inductive Step where
  | input (index : Nat)
  | add (left right : Nat)
  | multiply (line : Nat) (factor : Literal)
  deriving Repr

/-- References are looked up only in already computed lines. Clauses
outside the degree cap are rejected *before* expansion. -/
def raw (n d : Nat) (f : Formula) (rows : List Poly) : Step → Option Poly
  | .input i => do
      let c ← f[i]?
      if (InterfaceTable.clauseScope c).length≤d then some (clauseFalse n c) else none
  | .add i j => do
      let p ← rows[i]?
      let q ← rows[j]?
      return p++q
  | .multiply i l => do
      let p ← rows[i]?
      if l.index<n then some (mul p (literalFalse n l)) else none

def next (n d : Nat) (f : Formula) (rows : List Poly) (s : Step) : Option Poly := do
  let p ← raw n d f rows s
  let q := reduce p
  if degreeOK n d q then some q else none

def Good (a : Bits) (rows : List Poly) : Prop :=
  ∀ p∈rows, Fits a.length p ∧ odd (eval a p)=false

theorem raw_zero {n d : Nat} {f : Formula} {rows : List Poly} {s : Step} {p : Poly}
    {a : Bits} (al : a.length=n) (bd : Bounded n f) (sat : formulaSat a f=true)
    (good : Good a rows) (h : raw n d f rows s=some p) : odd (eval a p)=false := by
  subst n
  cases s with
  | input i =>
    simp only [raw] at h
    cases e : f[i]? with
    | none => simp [e] at h
    | some c =>
      rw [e] at h
      change (if (InterfaceTable.clauseScope c).length≤d then some (clauseFalse a.length c) else none)=some p at h
      split at h
      next =>
        have eq := Option.some.inj h
        subst p
        have hc : c∈f := List.mem_of_getElem? e
        rw [eval_clause_false a c (bd c hc),List.all_eq_true.mp sat c hc]
        rfl
      next => contradiction
  | add i j =>
    simp only [raw] at h
    cases e : rows[i]? with
    | none => simp [e] at h
    | some x =>
      cases g : rows[j]? with
      | none => simp [e,g] at h
      | some y =>
        simp [e,g] at h
        subst p
        rw [eval_append,odd_add,(good x (List.mem_of_getElem? e)).2,
          (good y (List.mem_of_getElem? g)).2]
        rfl
  | multiply i l =>
    simp only [raw] at h
    cases e : rows[i]? with
    | none => simp [e] at h
    | some x =>
      rw [e] at h
      change (if l.index<a.length then some (mul x (literalFalse a.length l)) else none)=some p at h
      split at h
      next =>
        have eq := Option.some.inj h
        subst p
        obtain ⟨fit,zero⟩ := good x (List.mem_of_getElem? e)
        rw [eval_mul fit (fits_literal _ _),odd_mul,zero]
        rfl
      next => contradiction

theorem next_good {n d : Nat} {f : Formula} {rows : List Poly} {s : Step} {p : Poly}
    {a : Bits} (al : a.length=n) (bd : Bounded n f) (sat : formulaSat a f=true)
    (good : Good a rows) (h : next n d f rows s=some p) :
    Fits a.length p ∧ odd (eval a p)=false := by
  unfold next at h
  cases e : raw n d f rows s with
  | none => simp [e] at h
  | some q =>
    rw [e] at h
    change (if degreeOK n d (reduce q) then some (reduce q) else none)=some p at h
    split at h
    next ok =>
      have eq := Option.some.inj h
      subst p
      refine ⟨?_,?_⟩
      · rw [al]
        exact degreeOK_fits ok
      · rw [odd_reduce]
        exact raw_zero al bd sat good e
    next => contradiction

def replay (n d : Nat) (f : Formula) : List Step → List Poly → Option (List Poly)
  | [],rows => some rows
  | s::ss,rows => do
      let p ← next n d f rows s
      replay n d f ss (rows++[p])

theorem replay_good {n d : Nat} {f : Formula} {rows out : List Poly} {ss : List Step}
    {a : Bits} (al : a.length=n) (bd : Bounded n f) (sat : formulaSat a f=true)
    (good : Good a rows) (h : replay n d f ss rows=some out) : Good a out := by
  induction ss generalizing rows with
  | nil => simp [replay] at h; subst out; exact good
  | cons s ss ih =>
    simp only [replay] at h
    cases e : next n d f rows s with
    | none => simp [e] at h
    | some p =>
      rw [e] at h
      change replay n d f ss (rows++[p])=some out at h
      apply ih ?_ h
      intro q hq
      rcases List.mem_append.mp hq with old|new
      · exact good q old
      · have eq : q=p := by simpa using new
        subst q
        exact next_good al bd sat good e

def verify (n d : Nat) (f : Formula) (ss : List Step) : Bool :=
  Refutation.boundedCheck n f &&
  match replay n d f ss [] with
  | none => false
  | some rows => rows.contains (constant n 1)

theorem verify_sound {n d : Nat} {f : Formula} {ss : List Step}
    (h : verify n d f ss=true) : ¬ Satisfiable f := by
  obtain ⟨bd,ok⟩ := Bool.and_eq_true_iff.mp h
  have b := (Refutation.bounded_check_iff n f).mp bd
  rintro sat
  obtain ⟨a,al,yes⟩ := (bounded_sat b).mp sat
  cases e : replay n d f ss [] with
  | none => simp [e] at ok
  | some rows =>
    rw [e] at ok
    have mem := List.contains_iff_mem.mp ok
    have bad := (replay_good al b yes (by simp [Good]) e (constant n 1) mem).2
    rw [←al,eval_constant] at bad
    contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus
