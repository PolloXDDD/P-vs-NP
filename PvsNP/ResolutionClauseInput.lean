import PvsNP.ResolutionComposedRules
import PvsNP.BooleanPCClauseWires

/-! Direct resolution proof of a named clause-falsity circuit's zero
output. No polynomial expansion or truth-table enumeration of the
whole clause is needed. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints gateFormula)
open BooleanPolynomial.Calculus.Closure (clauseGates clauseTail clauseWire literalGate joinGate)
open VariableElimination (has strip resolve)

theorem singleton_covered {db : Formula} {p : Clause} (h : p∈db) :
    Covered [p] db := by
  intro c hc
  simp at hc
  subst c
  exact ⟨p,h,fun _ h => h⟩

theorem singleton_weaken {db : Formula} {p q : Clause}
    (h : Covered [p] db) (sub : Subclause p q) : Covered [q] db := by
  intro c hc
  simp at hc
  subst c
  obtain ⟨a,ha,hs⟩ := h p (by simp)
  exact ⟨a,ha,subclause_trans hs sub⟩

theorem resolution_into {db : Formula} {p q t : Clause} {x : Nat}
    (hp : Covered [p] db) (hq : Covered [q] db) (v : valid x p q=true)
    (sub : Subclause (resolve x p q) t) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [t] out := by
  obtain ⟨a,ha,ap⟩ := hp p (by simp)
  obtain ⟨b,hb,bq⟩ := hq q (by simp)
  obtain ⟨ss,out,c,ok,mem,hs,len⟩ := resolve_covered v ha hb ap bq
  exact ⟨ss,out,ok,len,singleton_weaken (singleton_covered mem) (subclause_trans hs sub)⟩

def guardedClause (z : Nat) (c : Clause) : Clause := ⟨z,false⟩::c

def impliesLit (z x : Nat) (b : Bool) : Clause := [⟨z,false⟩,⟨x,b⟩]

theorem and_left_implication {db : Formula} {a b z : Nat}
    (ab : a≠b) (bz : b≠z)
    (g : ∀ c∈gateFormula z (joinGate a b),c∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [impliesLit z a true] out := by
  apply resolution_into (x := b)
    (p := [⟨a,true⟩,⟨b,true⟩,⟨z,false⟩])
    (q := [⟨a,true⟩,⟨b,false⟩,⟨z,false⟩])
  · exact singleton_covered (g _ (by simp [gateFormula,joinGate]))
  · exact singleton_covered (g _ (by simp [gateFormula,joinGate]))
  · simp [valid,has,ab,Ne.symm bz]
  · intro l hl
    simp [resolve,strip,ab,Ne.symm bz,impliesLit] at hl ⊢ <;> grind

theorem and_right_implication {db : Formula} {a b z : Nat}
    (ab : a≠b) (az : a≠z)
    (g : ∀ c∈gateFormula z (joinGate a b),c∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [impliesLit z b true] out := by
  apply resolution_into (x := a)
    (p := [⟨a,true⟩,⟨b,true⟩,⟨z,false⟩])
    (q := [⟨a,false⟩,⟨b,true⟩,⟨z,false⟩])
  · exact singleton_covered (g _ (by simp [gateFormula,joinGate]))
  · exact singleton_covered (g _ (by simp [gateFormula,joinGate]))
  · simp [valid,has,Ne.symm ab,Ne.symm az]
  · intro l hl
    simp [resolve,strip,Ne.symm ab,Ne.symm az,impliesLit] at hl ⊢ <;> grind

theorem literal_implication {db : Formula} {i : Nat} {l : Literal}
    (g : ∀ c∈gateFormula i (literalGate l),c∈db) :
    Covered [impliesLit i l.index (!l.positive)] db := by
  cases l with
  | mk x s =>
    cases s
    · apply singleton_weaken (p := [⟨x,true⟩,⟨i,false⟩])
      · exact singleton_covered (g _ (by simp [gateFormula,literalGate]))
      · intro q hq
        simpa [impliesLit,or_comm] using hq
    · apply singleton_weaken (p := [⟨x,false⟩,⟨i,false⟩])
      · exact singleton_covered (g _ (by simp [gateFormula,literalGate]))
      · intro q hq
        simpa [impliesLit,or_comm] using hq

theorem implication_trans {db : Formula} {z i x : Nat} {b : Bool}
    (zi : z≠i) (xi : x≠i)
    (p : Covered [impliesLit z i true] db)
    (q : Covered [impliesLit i x b] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [impliesLit z x b] out := by
  apply resolution_into (x := i) p q
  · simp [valid,has,impliesLit,zi,xi]
  · intro l hl
    simpa [resolve,strip,impliesLit,zi,xi] using hl

theorem move_guard {db : Formula} {a z : Nat} {c : Clause}
    (za : z≠a) (bd : ∀ l∈c,l.index≠a)
    (p : Covered [impliesLit z a true] db)
    (q : Covered [guardedClause a c] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [guardedClause z c] out := by
  apply resolution_into (x := a) p q
  · have absent : has a true c=false := by
      apply (VariableElimination.has_false _ _ _).mpr
      rintro ⟨l,hl,e,_⟩
      exact bd l hl e
    apply (valid_iff _ _ _).mpr
    refine ⟨by simp [has,impliesLit],by simp [has,impliesLit,za],?_,?_⟩
    · simp [has,guardedClause]
    · simp [has,guardedClause] at absent ⊢
      exact absent
  · intro l hl
    simp [resolve,strip,impliesLit,guardedClause,za] at hl ⊢ <;> grind

theorem remove_guarded_literal {db : Formula} {z : Nat} {l : Literal} {c : Clause}
    (fresh : z≠l.index)
    (p : Covered [guardedClause z (l::c)] db)
    (q : Covered [impliesLit z l.index (!l.positive)] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [guardedClause z c] out := by
  by_cases h : has l.index (!l.positive) c=true
  · obtain ⟨k,hk,e,s⟩ := (VariableElimination.has_exact _ _ _).mp h
    have kEq : k=⟨l.index,!l.positive⟩ := by cases k; simp_all
    exact ⟨[],db,rfl,by simp,singleton_weaken q (by
      intro v hv
      simp [impliesLit] at hv
      rcases hv with rfl|rfl
      · simp [guardedClause]
      · exact List.mem_cons_of_mem _ (kEq ▸ hk))⟩
  · have absent : has l.index (!l.positive) c=false := by
      cases e : has l.index (!l.positive) c <;> simp_all
    cases l with
    | mk x b =>
      cases b
      · apply resolution_into (x := x) q p
        · apply (valid_iff _ _ _).mpr
          refine ⟨by simp [has,impliesLit],by simp [has,impliesLit,fresh],?_,?_⟩
          · simp [has,guardedClause]
          · simp [has,guardedClause] at absent ⊢
            exact absent
        · intro v hv
          simp [resolve,strip,impliesLit,guardedClause,fresh] at hv ⊢ <;> grind
      · apply resolution_into (x := x) p q
        · apply (valid_iff _ _ _).mpr
          refine ⟨?_,?_,by simp [has,impliesLit],by simp [has,impliesLit]⟩
          · simp [has,guardedClause]
          · simp [has,guardedClause,fresh] at absent ⊢
            exact absent
        · intro v hv
          simp [resolve,strip,impliesLit,guardedClause,fresh] at hv ⊢ <;> grind

/-- Consume one actual pair of clause-circuit gates, replacing the
old guard by the fresh conjunction guard and removing one occurrence.
Opposite-sign duplicates are handled without resolving tautological
parents, and repeated same-sign literals may all disappear at once. -/
theorem guard_step {db : Formula} {a : Nat} {l : Literal} {c : Clause}
    (bd : ∀ k∈l::c,k.index<a)
    (lit : ∀ p∈gateFormula (a+1) (literalGate l),p∈db)
    (join : ∀ p∈gateFormula (a+2) (joinGate a (a+1)),p∈db)
    (src : Covered [guardedClause a (l::c)] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤5 ∧ Covered [guardedClause (a+2) c] out := by
  obtain ⟨ps,d1,h1,b1,i1⟩ := and_left_implication (a := a) (b := a+1) (z := a+2)
    (by omega) (by omega) join
  obtain ⟨qs,d2,h2,b2,i2⟩ := and_right_implication (a := a) (b := a+1) (z := a+2)
    (by omega) (by omega) (fun p hp => run_subset h1 p (join p hp))
  have inc12 := fun p hp => run_subset h2 p (run_subset h1 p hp)
  have lx := bd l (by simp)
  have lc := literal_implication (i := a+1) (l := l) (fun p hp => inc12 p (lit p hp))
  obtain ⟨rs,d3,h3,b3,i3⟩ := implication_trans (z := a+2) (i := a+1)
    (x := l.index) (by omega) (by omega) i2 lc
  obtain ⟨us,d4,h4,b4,i4⟩ := move_guard (a := a) (z := a+2) (by omega)
    (fun k hk => Nat.ne_of_lt (bd k hk))
    (covered_mono i1 (fun p hp => run_subset h3 p (run_subset h2 p hp)))
    (covered_mono src (fun p hp => run_subset h3 p (inc12 p hp)))
  obtain ⟨vs,out,h5,b5,target⟩ := remove_guarded_literal (z := a+2) (l := l)
    (by omega) i4 (covered_mono i3 (run_subset h4))
  refine ⟨ps++qs++rs++us++vs,out,?_,?_,target⟩
  · simp only [run_append,h1,Option.bind_some,h2,h3,h4,h5]
  · simp only [List.length_append]
    omega

theorem guard_tail {db : Formula} {a : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<a)
    (g : ∀ p∈constraints (a+1) (clauseTail a c),p∈db)
    (src : Covered [guardedClause a c] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤5*c.length ∧
      WirePin out (clauseWire a c) false := by
  induction c generalizing db a with
  | nil =>
    exact ⟨[],db,rfl,by simp,by simpa [guardedClause,clauseWire,WirePin,wireUnit] using src⟩
  | cons l ls ih =>
    change ∀ p∈gateFormula (a+1) (literalGate l)++
      (gateFormula (a+1+1) (joinGate a (a+1))++
      constraints (a+1+1+1) (clauseTail (a+2) ls)),p∈db at g
    obtain ⟨ps,mid,ok,len,guard⟩ := guard_step bd
      (fun p hp => g p (List.mem_append_left _ hp))
      (fun p hp => g p (List.mem_append_right _ (List.mem_append_left _ hp))) src
    obtain ⟨qs,out,done,bound,pin⟩ := ih (a := a+2) (db := mid)
      (fun k hk => Nat.lt_trans (bd k (by simp [hk])) (by omega))
      (fun p hp => run_subset ok p (g p (List.mem_append_right _ (List.mem_append_right _ hp)))) guard
    have eq : clauseWire a (l::ls)=clauseWire (a+2) ls := by
      simp [clauseWire]; omega
    refine ⟨ps++qs,out,?_,?_,eq.symm ▸ pin⟩
    · rw [run_append,ok]
      exact done
    · simp only [List.length_append,List.length_cons]
      omega

/-- A real source clause covers the initial guarded clause by
subsumption. Its named falsity output is then proved zero in at most
five numbered steps per literal occurrence, including tautologies
and empty clauses. No artificial zero premise is introduced. -/
theorem clause_falsity_zero {db : Formula} {start : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<start)
    (src : Covered [c] db)
    (g : ∀ p∈constraints start (clauseGates start c),p∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤5*c.length ∧
      WirePin out (clauseWire start c) false := by
  apply guard_tail bd _ (singleton_weaken src (fun l hl => List.mem_cons_of_mem _ hl))
  intro p hp
  exact g p (List.mem_append_right _ hp)

/-- Allocate the actual ordered falsity circuit from a source CNF
row. All gate premises are exactly the truth-table encoding; the
new wire is fresh and the checked proof has linear length. -/
theorem allocated_clause_falsity_zero {db : Formula} {start : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<start) (src : c∈db) :
    PvsNP.CircuitCNF.WellFormed start (clauseGates start c) ∧
      (clauseGates start c).length=1+2*c.length ∧
      start≤clauseWire start c ∧
      clauseWire start c<start+(clauseGates start c).length ∧
      ∃ ss out,run (db++constraints start (clauseGates start c)) ss=some out ∧
        ss.length≤5*c.length ∧ WirePin out (clauseWire start c) false := by
  refine ⟨BooleanPolynomial.Calculus.Closure.clause_gates_wf bd,
    BooleanPolynomial.Calculus.Closure.clause_gates_length _ _,?_,?_,?_⟩
  · simp [clauseWire]
  · rw [BooleanPolynomial.Calculus.Closure.clause_gates_length]
    simp [clauseWire]
  · exact clause_falsity_zero bd (singleton_covered (List.mem_append_left _ src))
      (fun p hp => List.mem_append_right _ hp)

end PvsNP.CNF.ResolutionProof
