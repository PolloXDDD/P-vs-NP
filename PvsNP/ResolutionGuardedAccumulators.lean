import PvsNP.ResolutionLocalSplit
import PvsNP.ResolutionWireGadgets

/-! Constant-width local links for a future clause accumulator
simulation. They preserve an implication from a pivot-stripped
accumulator to a full parent accumulator under the pivot guard. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (Gate gateFormula Model)
open BooleanPolynomial.Calculus.Closure (boundedWidth literalGate)
open VariableElimination (holds)

def guardedAcc (x : Nat) (b : Bool) (s p : Nat) : Clause :=
  [⟨x,b⟩,⟨s,false⟩,⟨p,true⟩]

def guardFree (x : Nat) (b : Bool) (s : Nat) : Clause :=
  [⟨x,b⟩,⟨s,false⟩]

def unitBit (i : Nat) (b : Bool) : Clause := [⟨i,b⟩]

theorem guarded_acc_holds (a : Nat→Bool) (x : Nat) (b : Bool) (s p : Nat) :
    holds a (guardedAcc x b s p) ↔ a x=b ∨ a s=false ∨ a p=true := by
  simp [holds,guardedAcc]

theorem guard_free_holds (a : Nat→Bool) (x : Nat) (b : Bool) (s : Nat) :
    holds a (guardFree x b s) ↔ a x=b ∨ a s=false := by
  simp [holds,guardFree]

theorem unit_bit_holds (a : Nat→Bool) (i : Nat) (b : Bool) :
    holds a (unitBit i b) ↔ a i=b := by simp [holds,unitBit]

theorem guarded_acc_falsifiable {x s p : Nat} {b : Bool}
    (xs : x≠s) (xp : x≠p) (sp : s≠p) : Falsifiable (guardedAcc x b s p) := by
  refine ⟨fun i => if i=x then !b else i==s,?_⟩
  intro l hl
  simp [guardedAcc] at hl
  rcases hl with rfl|rfl|rfl
  · cases b <;> simp
  · simp [Ne.symm xs]
  · simp [Ne.symm xp,Ne.symm sp]

theorem guard_free_falsifiable {x s : Nat} {b : Bool} (xs : x≠s) :
    Falsifiable (guardFree x b s) := by
  refine ⟨fun i => if i=x then !b else true,?_⟩
  intro l hl
  simp [guardFree] at hl
  rcases hl with rfl|rfl
  · cases b <;> simp
  · simp [Ne.symm xs]

theorem unit_bit_falsifiable (i : Nat) (b : Bool) : Falsifiable (unitBit i b) := by
  refine ⟨fun _ => !b,?_⟩
  intro l hl
  simp [unitBit] at hl
  subst l
  cases b <;> simp

def pairAdvance (x : Nat) (b : Bool) (s p lit sn pn : Nat) : Formula :=
  [guardedAcc x b s p]++gateFormula sn (andGate s lit)++
    gateFormula pn (andGate p lit)

theorem pair_advance_entails (x : Nat) (b : Bool) (s p lit sn pn : Nat)
    (a : Nat→Bool) (h : Residual.satisfies a (pairAdvance x b s p lit sn pn)) :
    holds a (guardedAcc x b sn pn) := by
  change Model a (pairAdvance x b s p lit sn pn) at h
  rw [pairAdvance,PvsNP.CircuitCNF.model_append,PvsNP.CircuitCNF.model_append,
    PvsNP.CircuitCNF.gate_correct,PvsNP.CircuitCNF.gate_correct] at h
  obtain ⟨⟨old,hs⟩,hp⟩ := h
  have v := (guarded_acc_holds a x b s p).mp (old _ (by simp))
  rw [guarded_acc_holds]
  change a sn=(a s && a lit) at hs
  change a pn=(a p && a lit) at hp
  rw [hs,hp]
  cases hx : a x <;> cases b <;> cases hs0 : a s <;> cases hp0 : a p <;> cases hv : a lit <;> simp_all

/-- A nonpivot occurrence advances both accumulators. Each local
certificate has width at most six and uses at most 2^6-1 steps;
all arbitrary aliases in the local alphabet are handled. -/
theorem pair_advance_proof {W : Nat} {db : Formula} {x s p lit sn pn : Nat} {b : Bool}
    (prior : boundedWidth W db) (kw : 6≤W)
    (covered : Covered (pairAdvance x b s p lit sn pn) db)
    (xs : x≠sn) (xp : x≠pn) (sp : sn≠pn) :
    ∃ ss out,run db ss=some out ∧ Covered [guardedAcc x b sn pn] out ∧
      ss.length+1≤64 ∧ boundedWidth W out := by
  apply local_split_on_coarse (k := 6) [x,s,p,lit,sn,pn] (by simp) kw _ _ covered prior
    (pair_advance_entails x b s p lit sn pn) (guarded_acc_falsifiable xs xp sp)
  · intro c hc l hl
    simp [pairAdvance,guardedAcc,gateFormula,andGate] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp at hl <;> rcases hl with rfl|rfl|rfl <;> simp
  · intro l hl
    simp [guardedAcc] at hl
    rcases hl with rfl|rfl|rfl <;> simp

def pivotAdvance (x : Nat) (b : Bool) (s p lit pn : Nat) : Formula :=
  [guardedAcc x b s p]++gateFormula lit (literalGate ⟨x,b⟩)++
    gateFormula pn (andGate p lit)

theorem pivot_advance_entails (x : Nat) (b : Bool) (s p lit pn : Nat)
    (a : Nat→Bool) (h : Residual.satisfies a (pivotAdvance x b s p lit pn)) :
    holds a (guardedAcc x b s pn) := by
  change Model a (pivotAdvance x b s p lit pn) at h
  rw [pivotAdvance,PvsNP.CircuitCNF.model_append,PvsNP.CircuitCNF.model_append,
    PvsNP.CircuitCNF.gate_correct,PvsNP.CircuitCNF.gate_correct] at h
  obtain ⟨⟨old,hl⟩,hp⟩ := h
  have v := (guarded_acc_holds a x b s p).mp (old _ (by simp))
  rw [guarded_acc_holds]
  change a lit= !(a x==b) at hl
  change a pn=(a p && a lit) at hp
  rw [hp,hl]
  cases hx : a x <;> cases b <;> cases hs0 : a s <;> cases hp0 : a p <;> simp_all

/-- The pivot occurrence advances the full accumulator alone.
Repeated same-sign pivot occurrences are allowed. -/
theorem pivot_advance_proof {W : Nat} {db : Formula} {x s p lit pn : Nat} {b : Bool}
    (prior : boundedWidth W db) (kw : 5≤W)
    (covered : Covered (pivotAdvance x b s p lit pn) db)
    (xs : x≠s) (xp : x≠pn) (sp : s≠pn) :
    ∃ ss out,run db ss=some out ∧ Covered [guardedAcc x b s pn] out ∧
      ss.length+1≤32 ∧ boundedWidth W out := by
  apply local_split_on_coarse (k := 5) [x,s,p,lit,pn] (by simp) kw _ _ covered prior
    (pivot_advance_entails x b s p lit pn) (guarded_acc_falsifiable xs xp sp)
  · intro c hc l hl
    simp [pivotAdvance,guardedAcc,gateFormula,literalGate,andGate] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp at hl <;> rcases hl with rfl|rfl|rfl <;> simp
  · intro l hl
    simp [guardedAcc] at hl
    rcases hl with rfl|rfl|rfl <;> simp

theorem guard_release_proof {W : Nat} {db : Formula} {x s p : Nat} {b : Bool}
    (prior : boundedWidth W db) (kw : 3≤W)
    (covered : Covered [guardedAcc x b s p,unitBit p false] db) (xs : x≠s) :
    ∃ ss out,run db ss=some out ∧ Covered [guardFree x b s] out ∧
      ss.length+1≤8 ∧ boundedWidth W out := by
  apply local_split_on_coarse (k := 3) [x,s,p] (by simp) kw _ _ covered prior _
    (guard_free_falsifiable xs)
  · intro c hc l hl
    simp at hc
    rcases hc with rfl|rfl <;> simp [guardedAcc,unitBit] at hl <;>
      rcases hl with rfl|rfl|rfl <;> simp
  · intro l hl
    simp [guardFree] at hl
    rcases hl with rfl|rfl <;> simp
  · intro a h
    have g := (guarded_acc_holds a x b s p).mp (h _ (by simp))
    have pu := (unit_bit_holds a p false).mp (h _ (by simp))
    rw [guard_free_holds]
    simp [pu] at g
    exact g

def guardJoin (x s t z : Nat) : Formula :=
  [guardFree x true s,guardFree x false t]++gateFormula z (andGate s t)

theorem guard_join_entails (x s t z : Nat) (a : Nat→Bool)
    (h : Residual.satisfies a (guardJoin x s t z)) : holds a (unitBit z false) := by
  change Model a (guardJoin x s t z) at h
  rw [guardJoin,PvsNP.CircuitCNF.model_append,PvsNP.CircuitCNF.gate_correct] at h
  obtain ⟨g,hz⟩ := h
  have ps := (guard_free_holds a x true s).mp (g _ (by simp))
  have ns := (guard_free_holds a x false t).mp (g _ (by simp))
  rw [unit_bit_holds]
  change a z=(a s && a t) at hz
  rw [hz]
  cases hx : a x <;> cases hs : a s <;> cases ht : a t <;> simp_all

/-- After both guarded parent implications are released, the AND
of the two stripped falsity outputs is forced to zero. -/
theorem guard_join_proof {W : Nat} {db : Formula} {x s t z : Nat}
    (prior : boundedWidth W db) (kw : 4≤W) (covered : Covered (guardJoin x s t z) db) :
    ∃ ss out,run db ss=some out ∧ Covered [unitBit z false] out ∧
      ss.length+1≤16 ∧ boundedWidth W out := by
  apply local_split_on_coarse (k := 4) [x,s,t,z] (by simp) kw _ _ covered prior
    (guard_join_entails x s t z) (unit_bit_falsifiable z false)
  · intro c hc l hl
    simp [guardJoin,guardFree,gateFormula,andGate] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hl <;>
      rcases hl with rfl|rfl|rfl <;> simp
  · intro l hl
    simp [unitBit] at hl
    subst l
    simp

end PvsNP.CNF.ResolutionProof
