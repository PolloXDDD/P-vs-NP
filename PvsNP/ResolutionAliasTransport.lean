import PvsNP.ResolutionWireRules

/-! Direct local consequence on an explicitly listed finite support.
The support length, not the largest wire number, controls the proof
bound. Unlike step-by-step injective renaming, this construction also
permits aliases among the local indices. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (eliminateMany holds)

def supportScope (scope : List Nat) (target : Clause) : List Nat :=
  scope.filter fun i => !(target.any fun l => l.index==i)

theorem support_scope_length (scope : List Nat) (target : Clause) :
    (supportScope scope target).length≤scope.length :=
  List.length_filter_le _ _

theorem support_target_not_eliminated {scope : List Nat} {c : Clause} {l : Literal} (hl : l∈c) :
    l.index∉supportScope scope c := by
  intro hm
  have bit : c.any (fun r => r.index==l.index)=true := List.any_eq_true.mpr ⟨l,hl,by simp⟩
  have no := (List.mem_filter.mp hm).2
  simp [bit] at no

theorem support_retained_index {scope : List Nat} {target : Clause} {i : Nat}
    (mem : i∈scope) (no : i∉supportScope scope target) : ∃ l∈target,l.index=i := by
  by_cases e : target.any (fun l => l.index==i)=true
  · obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp e
    exact ⟨l,hl,by simpa using eq⟩
  · exact False.elim (no (List.mem_filter.mpr ⟨mem,by simp [e]⟩))

theorem supported_consequence {scope : List Nat} {C : Nat} {f : Formula} {target : Clause}
    (bd : ∀ c∈f,∀ l∈c,l.index∈scope) (count : f.length≤C)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (falsifies : ∃ a : Nat→Bool,∀ l∈target,a l.index≠l.positive) :
    ∃ ss g c,run f ss=some g ∧ c∈g ∧ Subclause c target ∧
      ss.length≤localSteps C scope.length := by
  obtain ⟨a,fa⟩ := falsifies
  let xs := supportScope scope target
  have fail : ¬ Residual.satisfies a (eliminateMany xs f) := by
    intro sat
    obtain ⟨b,agree,model⟩ := (VariableElimination.eliminateMany_correct xs f a).mp sat
    obtain ⟨l,hl,yes⟩ := entails b model
    exact fa l hl ((agree l.index (support_target_not_eliminated hl)).trans yes)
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
    obtain ⟨r,hr,eq⟩ := support_retained_index lt no
    have nf : a l.index≠l.positive := fun yes => hfalse ⟨l,hl,yes⟩
    have rf : a l.index≠r.positive := by rw [←eq]; exact fa r hr
    have only_one (v x y : Bool) (hx : v≠x) (hy : v≠y) : x=y := by
      cases v <;> cases x <;> cases y <;> simp_all
    have sign : l.positive=r.positive := only_one _ _ _ nf rf
    have same : l=r := by cases l; cases r; simp_all
    exact same.symm ▸ hr
  · exact Nat.le_trans (construct_length count compiled) (steps_mono C (support_scope_length scope target))

theorem mapped_entails {r : Nat→Nat} {f : Formula} {target : Clause}
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target) :
    ∀ a : Nat→Bool,Residual.satisfies a (rename r f) → holds a (target.map (renameLit r)) := by
  intro a h
  have orig : Residual.satisfies (fun i => a (r i)) f := by
    intro c hc
    obtain ⟨l,hl,yes⟩ := h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    exact ⟨q,hq,yes⟩
  obtain ⟨l,hl,yes⟩ := entails _ orig
  exact ⟨renameLit r l,List.mem_map.mpr ⟨l,hl,rfl⟩,yes⟩

/-- An arbitrary map, including one identifying several local wires,
preserves the local implication. Derive a new local proof on its
finite image support rather than attempting an invalid pivot rename. -/
theorem mapped_covered_consequence {k C : Nat} {r : Nat→Nat} {f db : Formula} {target : Clause}
    (bd : BooleanPolynomial.Bounded k f) (count : f.length≤C)
    (covered : Covered (rename r f) db)
    (entails : ∀ a : Nat→Bool,Residual.satisfies a f → holds a target)
    (falsifies : ∃ a : Nat→Bool,∀ l∈target.map (renameLit r),a l.index≠l.positive) :
    ∃ ts out c,run db ts=some out ∧ c∈out ∧ Subclause c (target.map (renameLit r)) ∧
      ts.length≤localSteps C k := by
  let scope := (List.range k).map r
  have fit : ∀ c∈rename r f,∀ l∈c,l.index∈scope := by
    intro c hc l hl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨q.index,List.mem_range.mpr (bd d hd q hq),rfl⟩
  obtain ⟨ss,g,c,ok,mem,sub,bound⟩ := supported_consequence fit
    (show (rename r f).length≤C by simpa using count) (mapped_entails entails) falsifies
  obtain ⟨ts,out,runok,cov,len⟩ := run_covered covered ok
  obtain ⟨a,ha,asub⟩ := cov c mem
  exact ⟨ts,out,a,runok,ha,subclause_trans asub sub,Nat.le_trans len (by simpa [scope] using bound)⟩

/-- If the requested wires are different, an equality can be derived
even when other local wires coincide. Identical outputs require no
constraint and are represented by an empty requested formula. -/
def aliasEqual (i j : Nat) : Formula := if i=j then [] else wireEqual i j

theorem alias_equality_proof {k C i j : Nat} {r : Nat→Nat} {f db : Formula}
    (bd : BooleanPolynomial.Bounded k f) (cnt : f.length≤C)
    (covered : Covered (rename r f) db)
    (eq : ∀ a : Nat→Bool,Residual.satisfies a f → a i=a j) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps C k ∧ Covered (aliasEqual (r i) (r j)) out := by
  by_cases alias : r i=r j
  · exact ⟨[],db,rfl,by simp,by simp [aliasEqual,alias,Covered]⟩
  · have fst := equality_target_falsifiable alias true
    have snd := equality_target_falsifiable alias false
    obtain ⟨ps,u,p,pu,pm,subp,pl⟩ := mapped_covered_consequence bd cnt covered
      (equality_entails eq true) (by simpa [wireClause,renameLit] using fst)
    obtain ⟨qs,v,q,qv,qm,subq,ql⟩ := mapped_covered_consequence bd cnt
      (covered_mono covered (run_subset pu)) (equality_entails eq false)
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

theorem alias_gadget_proof {g : WireGadget} {r : Nat→Nat} {db : Formula}
    (h : g∈gadgets) (covered : Covered (rename r g.formula) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps (4*g.gates.length) g.width ∧
      Covered (aliasEqual (r g.lhs) (r g.rhs)) out := by
  have fit := gadgets_valid h
  exact alias_equality_proof (BooleanPolynomial.Calculus.Closure.constraints_bounded fit.1.1 (Nat.le_refl _))
    (PvsNP.CircuitCNF.constraints_clauses _ _) covered (gadget_entails fit.2)

end PvsNP.CNF.ResolutionProof
