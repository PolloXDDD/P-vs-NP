import PvsNP.ResolutionAliasTransport
import PvsNP.DecisionSimplify

/-! Aliased equality premises can become tautological. They need
not have an ambient proof: delete only those already true on every
assignment, and derive from the remaining genuinely covered rows. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (holds)
open DecisionSimplify (taut taut_holds)

def livePremises (f : Formula) : Formula := f.filter fun c => !taut c

def LiveCovered (f db : Formula) : Prop := Covered (livePremises f) db

theorem live_models (f : Formula) (a : Nat→Bool) :
    Residual.satisfies a (livePremises f) ↔ Residual.satisfies a f := by
  constructor
  · intro h c hc
    cases e : taut c with
    | false => exact h c (List.mem_filter.mpr ⟨hc,by simp [e]⟩)
    | true => exact taut_holds e a
  · intro h c hc
    exact h c (List.mem_filter.mp hc).1

theorem live_covered_mono {f db out : Formula} (h : LiveCovered f db)
    (inc : ∀ c∈db,c∈out) : LiveCovered f out :=
  covered_mono h inc

theorem mapped_live_consequence {k C : Nat} {r : Nat→Nat} {f db : Formula} {target : Clause}
    (bd : BooleanPolynomial.Bounded k f) (count : f.length≤C)
    (covered : LiveCovered (rename r f) db)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (falsifies : ∃ a : Nat→Bool,∀ l∈target.map (renameLit r),a l.index≠l.positive) :
    ∃ ts out c,run db ts=some out ∧ c∈out ∧ Subclause c (target.map (renameLit r)) ∧
      ts.length≤localSteps C k := by
  let scope := (List.range k).map r
  have fit : ∀ c∈livePremises (rename r f),∀ l∈c,l.index∈scope := by
    intro c hc l hl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨q.index,List.mem_range.mpr (bd d hd q hq),rfl⟩
  have cnt : (livePremises (rename r f)).length≤C :=
    Nat.le_trans (List.length_filter_le _ _) (by simpa using count)
  obtain ⟨ss,g,c,ok,mem,sub,bound⟩ := supported_consequence fit cnt
    (fun a h => mapped_entails entails a ((live_models _ a).mp h)) falsifies
  obtain ⟨ts,out,runok,cov,len⟩ := run_covered covered ok
  obtain ⟨a,ha,asub⟩ := cov c mem
  exact ⟨ts,out,a,runok,ha,subclause_trans asub sub,Nat.le_trans len (by simpa [scope] using bound)⟩

theorem live_alias_equality {k C i j : Nat} {r : Nat→Nat} {f db : Formula}
    (bd : BooleanPolynomial.Bounded k f) (cnt : f.length≤C)
    (covered : LiveCovered (rename r f) db)
    (eq : ∀ a : Nat→Bool,Residual.satisfies a f → a i=a j) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps C k ∧ Covered (aliasEqual (r i) (r j)) out := by
  by_cases alias : r i=r j
  · exact ⟨[],db,rfl,by simp,by simp [aliasEqual,alias,Covered]⟩
  · have fst := equality_target_falsifiable alias true
    have snd := equality_target_falsifiable alias false
    obtain ⟨ps,u,p,pu,pm,subp,pl⟩ := mapped_live_consequence bd cnt covered
      (equality_entails eq true) (by simpa [wireClause,renameLit] using fst)
    obtain ⟨qs,v,q,qv,qm,subq,ql⟩ := mapped_live_consequence bd cnt
      (live_covered_mono covered (run_subset pu)) (equality_entails eq false)
      (by simpa [wireClause,renameLit] using snd)
    refine ⟨ps++qs,v,?_,?_,?_⟩
    · rw [run_append,pu]
      exact qv
    · simp only [List.length_append]
      omega
    · intro c hc
      simp [aliasEqual,alias,wireEqual] at hc
      rcases hc with rfl|rfl
      · exact ⟨p,run_subset qv p pm,by simpa [wireClause,renameLit] using subp⟩
      · exact ⟨q,qm,by simpa [wireClause,renameLit] using subq⟩

theorem live_alias_unit {k C i : Nat} {r : Nat→Nat} {f db : Formula} {b : Bool}
    (bd : BooleanPolynomial.Bounded k f) (cnt : f.length≤C)
    (covered : LiveCovered (rename r f) db)
    (eq : ∀ a : Nat→Bool,Residual.satisfies a f → a i=b) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps C k ∧ Covered [wireUnit (r i) b] out := by
  obtain ⟨ss,out,c,ok,mem,sub,bound⟩ := mapped_live_consequence bd cnt covered
    (fun a h => (wire_unit_model a i b).mpr (eq a h))
    (by simpa [wireUnit,renameLit] using unit_target_falsifiable (r i) b)
  refine ⟨ss,out,ok,bound,?_⟩
  intro q hq
  simp at hq
  subst q
  exact ⟨c,mem,by simpa [wireUnit,renameLit] using sub⟩

theorem live_binary_congruence (op : Bool→Bool→Bool) {r : Nat→Nat} {db : Formula}
    (cov : LiveCovered (rename r (binaryCongruence op)) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps 12 6 ∧
      Covered (aliasEqual (r 4) (r 5)) out :=
  live_alias_equality (binary_congruence_bounded op) (binary_congruence_count op) cov
    (binary_congruence_entails op)

theorem live_gadget {g : WireGadget} {r : Nat→Nat} {db : Formula}
    (h : g∈gadgets) (cov : LiveCovered (rename r g.formula) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps (4*g.gates.length) g.width ∧
      Covered (aliasEqual (r g.lhs) (r g.rhs)) out := by
  have fit := gadgets_valid h
  exact live_alias_equality (BooleanPolynomial.Calculus.Closure.constraints_bounded fit.1.1 (Nat.le_refl _))
    (PvsNP.CircuitCNF.constraints_clauses _ _) cov (gadget_entails fit.2)

def equalityTransPremises : Formula := wireEqual 0 1++wireEqual 1 2

theorem equality_trans_entails (a : Nat→Bool) (h : Residual.satisfies a equalityTransPremises) :
    a 0=a 2 := by
  obtain ⟨p,q⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  exact ((wire_equal_model a 0 1).mp p).trans ((wire_equal_model a 1 2).mp q)

theorem live_equality_trans {r : Nat→Nat} {db : Formula}
    (cov : LiveCovered (rename r equalityTransPremises) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps 4 3 ∧
      Covered (aliasEqual (r 0) (r 2)) out := by
  apply live_alias_equality _ _ cov equality_trans_entails
  · intro c hc l hl
    simp [equalityTransPremises,wireEqual,wireClause] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> decide
  · decide

def equalityUnitPremises (b : Bool) : Formula := wireEqual 0 1++[wireUnit 0 b]

theorem equality_unit_entails (b : Bool) (a : Nat→Bool) (h : Residual.satisfies a (equalityUnitPremises b)) :
    a 1=b := by
  obtain ⟨p,q⟩ := (PvsNP.CircuitCNF.model_append a _ _).mp h
  exact ((wire_equal_model a 0 1).mp p).symm.trans ((wire_unit_model a 0 b).mp (q _ (by simp)))

theorem live_equality_unit (b : Bool) {r : Nat→Nat} {db : Formula}
    (cov : LiveCovered (rename r (equalityUnitPremises b)) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 3 2 ∧ Covered [wireUnit (r 1) b] out := by
  apply live_alias_unit _ _ cov (equality_unit_entails b)
  · intro c hc l hl
    simp [equalityUnitPremises,wireEqual,wireClause,wireUnit] at hc
    rcases hc with rfl|rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> simp
  · simp [equalityUnitPremises,wireEqual]

end PvsNP.CNF.ResolutionProof
