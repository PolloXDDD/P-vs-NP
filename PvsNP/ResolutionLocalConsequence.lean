import PvsNP.ExtendedPCSize
import PvsNP.ResolutionGenerate

/-! A bounded local consequence can be derived as a subclause without
adding the negation of the desired conclusion as an extra premise.
Only the variables outside the target are eliminated. The bound is
intended for fixed-size truth-table gadgets, not arbitrary SAT search. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (positive negative untouched eliminate eliminateMany holds)

def clauseGrowth (C : Nat) : Nat → Nat
  | 0 => C
  | k+1 => clauseGrowth C k+(clauseGrowth C k)^2

def localSteps (C : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => localSteps C k+(clauseGrowth C k)^2

theorem pairs_length (x : Nat) (f : Formula) :
    (pairs x f).length=(positive x f).length*(negative x f).length := by
  unfold pairs
  induction positive x f with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    rw [Nat.succ_mul,Nat.add_comm]

theorem pairs_length_le (x : Nat) (f : Formula) : (pairs x f).length≤f.length^2 := by
  rw [pairs_length,Nat.pow_two]
  exact Nat.mul_le_mul (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem eliminate_count_bound (x : Nat) (f : Formula) :
    (eliminate x f).length≤f.length+f.length^2 := by
  rw [VariableElimination.eliminate_clause_count]
  have a : (untouched x f).length≤f.length := List.length_filter_le _ _
  have b := pairs_length_le x f
  rw [pairs_length] at b
  omega

theorem growth_mono (C : Nat) {k j : Nat} (h : k≤j) :
    clauseGrowth C k≤clauseGrowth C j := by
  induction j with
  | zero =>
    have e : k=0 := by omega
    subst k
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : k=j+1
    · subst k; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by simp [clauseGrowth])

theorem steps_mono (C : Nat) {k j : Nat} (h : k≤j) :
    localSteps C k≤localSteps C j := by
  induction j with
  | zero =>
    have e : k=0 := by omega
    subst k
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : k=j+1
    · subst k; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by simp [localSteps])

theorem growth_capacity_mono {C D : Nat} (h : C≤D) (k : Nat) :
    clauseGrowth C k≤clauseGrowth D k := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.add_le_add ih (Nat.pow_le_pow_left ih 2)

theorem steps_capacity_mono {C D : Nat} (h : C≤D) (k : Nat) :
    localSteps C k≤localSteps D k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (Nat.pow_le_pow_left (growth_capacity_mono h k) 2)

theorem eliminate_many_count {C : Nat} {f : Formula} (bound : f.length≤C) (xs : List Nat) :
    (eliminateMany xs f).length≤clauseGrowth C xs.length := by
  induction xs with
  | nil => exact bound
  | cons x xs ih =>
    have b := eliminate_count_bound x (eliminateMany xs f)
    have sq := Nat.pow_le_pow_left ih 2
    exact Nat.le_trans b (Nat.add_le_add ih sq)

theorem construct_length {C : Nat} {f db g : Formula} {xs : List Nat} {ss : List Step}
    (bound : f.length≤C) (h : construct xs f db=some (ss,g)) :
    ss.length≤localSteps C xs.length := by
  induction xs generalizing db ss g with
  | nil => simp [construct] at h; obtain ⟨rfl,rfl⟩ := h; simp [localSteps]
  | cons x xs ih =>
    cases e : construct xs f db with
    | none => simp [construct,e] at h
    | some pair =>
      obtain ⟨ps,t⟩ := pair
      let ts := pivotProof x (eliminateMany xs f) t
      cases er : run t ts with
      | none =>
        change run t (pivotProof x (eliminateMany xs f) t)=none at er
        simp [construct,e,er] at h
      | some v =>
        change run t (pivotProof x (eliminateMany xs f) t)=some v at er
        have e' : construct (x::xs) f db=some (ps++ts,v) := by
          simp [construct,e,ts,er]
        rw [e'] at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have a := ih e
        have b := pairs_length_le x (eliminateMany xs f)
        have c := Nat.pow_le_pow_left (eliminate_many_count bound xs) 2
        have tc : ts.length≤(clauseGrowth C xs.length)^2 := by
          change ((pairs x (eliminateMany xs f)).map _).length≤_
          rw [List.length_map]
          exact Nat.le_trans b c
        simpa [localSteps,List.length_append] using Nat.add_le_add a tc

/-- Eliminate all local indices not appearing in the target clause. -/
def localScope (k : Nat) (target : Clause) : List Nat :=
  (List.range k).filter fun i => !(target.any fun l => l.index==i)

theorem local_scope_length (k : Nat) (c : Clause) : (localScope k c).length≤k := by
  simpa [localScope] using (List.length_filter_le (fun i => !(c.any fun l => l.index==i)) (List.range k))

theorem target_not_eliminated {k : Nat} {c : Clause} {l : Literal} (hl : l∈c) :
    l.index∉localScope k c := by
  intro hm
  have bit : c.any (fun r => r.index==l.index)=true := List.any_eq_true.mpr ⟨l,hl,by simp⟩
  have no := (List.mem_filter.mp hm).2
  simp [bit] at no

theorem retained_target_index {k : Nat} {target : Clause} {i : Nat}
    (bd : i<k) (no : i∉localScope k target) : ∃ l∈target,l.index=i := by
  by_cases e : target.any (fun l => l.index==i)=true
  · obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp e
    exact ⟨l,hl,by simpa using eq⟩
  · exact False.elim (no (List.mem_filter.mpr ⟨List.mem_range.mpr bd,by simp [e]⟩))

/-- If a non-tautological target is entailed, elimination of all other
variables yields a clause whose signed literals are a subset of it.
No weakening rule, extra assumption, or arbitrary semantic inference
is used in the resulting numbered resolution derivation. -/
theorem local_consequence {k C : Nat} {f : Formula} {target : Clause}
    (bd : BooleanPolynomial.Bounded k f) (count : f.length≤C)
    (entails : ∀ a : Nat→Bool, Residual.satisfies a f → holds a target)
    (falsifies : ∃ a : Nat→Bool, ∀ l∈target,a l.index≠l.positive) :
    ∃ ss g c,run f ss=some g ∧ c∈g ∧ (∀ l∈c,l∈target) ∧ ss.length≤localSteps C k := by
  obtain ⟨a,fa⟩ := falsifies
  let xs := localScope k target
  have fail : ¬ Residual.satisfies a (eliminateMany xs f) := by
    intro sat
    obtain ⟨b,agree,model⟩ := (VariableElimination.eliminateMany_correct xs f a).mp sat
    obtain ⟨l,hl,yes⟩ := entails b model
    exact fa l hl ((agree l.index (target_not_eliminated hl)).trans yes)
  have witness : ∃ c∈eliminateMany xs f,¬ holds a c := by
    classical
    by_cases h : ∃ c∈eliminateMany xs f,¬ holds a c
    · exact h
    · exfalso
      apply fail
      intro c hc
      exact Classical.byContradiction fun no => h ⟨c,hc,no⟩
  obtain ⟨c,hc,hfalse⟩ := witness
  obtain ⟨ss,g,compiled,runok,sub⟩ := construct_correct xs f f (fun _ hm => hm)
  refine ⟨ss,g,c,runok,sub c hc,?_,?_⟩
  · intro l hl
    obtain ⟨orig,ho,hm⟩ := eliminateMany_origin xs f c hc l hl
    have lt := bd orig ho l hm
    have no := VariableElimination.eliminateMany_absent xs f c hc l hl
    obtain ⟨r,hr,eq⟩ := retained_target_index lt no
    have nf : a l.index≠l.positive := fun yes => hfalse ⟨l,hl,yes⟩
    have rf : a l.index≠r.positive := by rw [←eq]; exact fa r hr
    have only_one (v x y : Bool) (hx : v≠x) (hy : v≠y) : x=y := by
      cases v <;> cases x <;> cases y <;> simp_all
    have sign : l.positive=r.positive := only_one _ _ _ nf rf
    have same : l=r := by cases l; cases r; simp_all
    exact same.symm ▸ hr
  · exact Nat.le_trans (construct_length count compiled) (steps_mono C (local_scope_length k target))

end PvsNP.CNF.ResolutionProof
