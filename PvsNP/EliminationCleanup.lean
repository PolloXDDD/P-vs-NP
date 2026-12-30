import PvsNP.ParityExtension

/-! Semantics-preserving simplification at every elimination step.
The parity lower bound survives removal of tautologies and duplicate
clauses, showing that they are not responsible for the obstruction. -/
set_option autoImplicit false
namespace PvsNP.CNF.VariableElimination
open Residual (satisfies)

def taut (c : Clause) : Bool :=
  c.any fun l => c.any fun r => l.index==r.index && l.positive != r.positive

theorem taut_holds (a : Nat → Bool) (c : Clause) (h : taut c=true) : holds a c := by
  obtain ⟨l,hl,hy⟩ := List.any_eq_true.mp h
  obtain ⟨r,hr,eq⟩ := List.any_eq_true.mp hy
  have e : l.index=r.index ∧ l.positive≠r.positive := by simpa using eq
  cases b : a l.index
  · cases v : l.positive
    · exact ⟨l,hl,b.trans v.symm⟩
    · have rv : r.positive=false := by
        cases er : r.positive
        · rfl
        · exact False.elim (e.2 (v.trans er.symm))
      exact ⟨r,hr,by rw [←e.1,b,rv]⟩
  · cases v : l.positive
    · have rv : r.positive=true := by
        cases er : r.positive
        · exact False.elim (e.2 (v.trans er.symm))
        · rfl
      exact ⟨r,hr,by rw [←e.1,b,rv]⟩
    · exact ⟨l,hl,b.trans v.symm⟩

def cleanup (f : Formula) : Formula :=
  ((f.filter fun c => !taut c).map List.eraseDups).eraseDups

theorem cleanup_correct (a : Nat → Bool) (f : Formula) :
    satisfies a (cleanup f) ↔ satisfies a f := by
  constructor
  · intro h c hc
    cases e : taut c with
    | true => exact taut_holds a c e
    | false =>
      have mem : c.eraseDups ∈ cleanup f := List.mem_eraseDups.mpr
        (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,by simp [e]⟩,rfl⟩)
      obtain ⟨l,hl,yes⟩ := h _ mem
      exact ⟨l,List.mem_eraseDups.mp hl,yes⟩
  · intro h c hc
    obtain ⟨orig,hm,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    obtain ⟨l,hl,yes⟩ := h orig (List.mem_filter.mp hm).1
    exact ⟨l,List.mem_eraseDups.mpr hl,yes⟩

def eliminateClean : List Nat → Formula → Formula
  | [],f => cleanup f
  | x::xs,f => cleanup (eliminate x (eliminateClean xs f))

theorem eliminateClean_exact (xs : List Nat) (f : Formula) (a : Nat → Bool) :
    satisfies a (eliminateClean xs f) ↔ satisfies a (eliminateMany xs f) := by
  induction xs generalizing a with
  | nil => exact cleanup_correct a f
  | cons x xs ih =>
    simp only [eliminateClean,eliminateMany,cleanup_correct,eliminate_correct]
    constructor
    · rintro ⟨b,h⟩
      exact ⟨b,(ih _).mp h⟩
    · rintro ⟨b,h⟩
      exact ⟨b,(ih _).mpr h⟩

end PvsNP.CNF.VariableElimination

namespace PvsNP.CNF.ParityProjection
open VariableElimination (eliminateClean eliminateClean_exact)

def cleanProjected (n : Nat) : Formula := eliminateClean (auxiliary n) (extended n)

theorem cleanProjected_correct (n : Nat) : RepresentsEven n (cleanProjected n) := by
  intro w len
  exact (eliminateClean_exact _ _ _).trans (projected_correct n w len)

theorem cleanProjected_size (k : Nat) : 2^k≤(cleanProjected (k+1)).length :=
  parity_clause_lower k _ (cleanProjected_correct (k+1))

end PvsNP.CNF.ParityProjection
