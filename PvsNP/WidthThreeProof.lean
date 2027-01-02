import PvsNP.WidthThreeComplexity
import PvsNP.ResolutionClauseInput

/-! Checked resolution transport through the actual rectangular OR
accumulators. Every produced clause is covered by a genuine numbered
derivation; no weakening axiom or assumed accumulator pin is used. -/
set_option autoImplicit false
namespace PvsNP.CNF.WidthThree
open PvsNP.CircuitCNF (constraints gateFormula)
open ExtendedResolution.Trace (padded_mem)
open ResolutionProof
open VariableElimination (has strip resolve)

def posGuard (a : Nat) (c : Clause) : Clause := ⟨a,true⟩::c

def slotImp (z x : Nat) (b : Bool) : Clause := [⟨x,b⟩,⟨z,true⟩]

theorem slot_prev_imp {db : Formula} {a : Nat} {l : Literal}
    (lt : l.index<a)
    (g : ∀ c∈gateFormula (a+1) (slotGate a (some l)),c∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [slotImp (a+1) a false] out := by
  have ax : a≠l.index := by omega
  have zx : a+1≠l.index := by omega
  apply resolution_into (x := l.index)
    (p := [⟨a,false⟩,⟨l.index,true⟩,⟨a+1,true⟩])
    (q := [⟨a,false⟩,⟨l.index,false⟩,⟨a+1,true⟩])
  · exact singleton_covered (g _ (by simp [gateFormula,slotGate]))
  · exact singleton_covered (g _ (by simp [gateFormula,slotGate]))
  · simp [valid,has,ax,zx]
  · intro k hk
    simp [resolve,strip,slotImp,ax,zx] at hk ⊢ <;> grind

theorem slot_lit_imp {db : Formula} {a : Nat} {l : Literal}
    (lt : l.index<a)
    (g : ∀ c∈gateFormula (a+1) (slotGate a (some l)),c∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [slotImp (a+1) l.index (!l.positive)] out := by
  have xa : l.index≠a := by omega
  apply resolution_into (x := a)
    (p := [⟨a,true⟩,⟨l.index,!l.positive⟩,⟨a+1,true⟩])
    (q := [⟨a,false⟩,⟨l.index,!l.positive⟩,⟨a+1,true⟩])
  · exact singleton_covered (g _ (by cases h : l.positive <;> simp [gateFormula,slotGate,h]))
  · exact singleton_covered (g _ (by cases h : l.positive <;> simp [gateFormula,slotGate,h]))
  · simp [valid,has,xa]
  · intro k hk
    simp [resolve,strip,slotImp,xa] at hk ⊢ <;> grind

theorem move_pos_guard {db : Formula} {a z : Nat} {c : Clause}
    (za : z≠a) (bd : ∀ l∈c,l.index≠a)
    (p : Covered [posGuard a c] db) (q : Covered [slotImp z a false] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [posGuard z c] out := by
  apply resolution_into (x := a) p q
  · have absent : has a false c=false := by
      apply (VariableElimination.has_false _ _ _).mpr
      rintro ⟨l,hl,e,_⟩
      exact bd l hl e
    apply (valid_iff _ _ _).mpr
    exact ⟨by simp [has,posGuard],by simp [has,posGuard] at absent ⊢; exact absent,
      by simp [has,slotImp],by simp [has,slotImp,za]⟩
  · intro l hl
    simp [resolve,strip,slotImp,posGuard,za] at hl ⊢ <;> grind

theorem remove_pos_literal {db : Formula} {z : Nat} {l : Literal} {c : Clause}
    (fresh : z≠l.index)
    (p : Covered [posGuard z (l::c)] db)
    (q : Covered [slotImp z l.index (!l.positive)] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [posGuard z c] out := by
  by_cases h : has l.index (!l.positive) c=true
  · obtain ⟨k,hk,e,s⟩ := (VariableElimination.has_exact _ _ _).mp h
    have kEq : k=⟨l.index,!l.positive⟩ := by cases k; simp_all
    exact ⟨[],db,rfl,by simp,singleton_weaken q (by
      intro v hv
      simp [slotImp] at hv
      rcases hv with rfl|rfl
      · exact List.mem_cons_of_mem _ (kEq ▸ hk)
      · simp [posGuard])⟩
  · have absent : has l.index (!l.positive) c=false := by
      cases e : has l.index (!l.positive) c <;> simp_all
    cases l with
    | mk x b =>
      cases b
      · apply resolution_into (x := x) q p
        · apply (valid_iff _ _ _).mpr
          refine ⟨by simp [has,slotImp],by simp [has,slotImp],?_,?_⟩
          · simp [has,posGuard]
          · simp [has,posGuard,fresh] at absent ⊢
            exact absent
        · intro v hv
          simp [resolve,strip,slotImp,posGuard,fresh] at hv ⊢ <;> grind
      · apply resolution_into (x := x) p q
        · apply (valid_iff _ _ _).mpr
          refine ⟨?_,?_,by simp [has,slotImp],by simp [has,slotImp,fresh]⟩
          · simp [has,posGuard]
          · simp [has,posGuard] at absent ⊢
            exact absent
        · intro v hv
          simp [resolve,strip,slotImp,posGuard,fresh] at hv ⊢ <;> grind

theorem active_guard_step {db : Formula} {a : Nat} {l : Literal} {c : Clause}
    (bd : ∀ k∈l::c,k.index<a)
    (g : ∀ p∈gateFormula (a+1) (slotGate a (some l)),p∈db)
    (src : Covered [posGuard a (l::c)] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤4 ∧ Covered [posGuard (a+1) c] out := by
  have lx := bd l (by simp)
  obtain ⟨ps,d1,h1,b1,i1⟩ := slot_prev_imp lx g
  obtain ⟨qs,d2,h2,b2,i2⟩ := slot_lit_imp lx (fun p hp => run_subset h1 p (g p hp))
  obtain ⟨rs,d3,h3,b3,i3⟩ := move_pos_guard (a := a) (z := a+1) (by omega)
    (fun k hk => Nat.ne_of_lt (bd k hk))
    (covered_mono src (fun p hp => run_subset h2 p (run_subset h1 p hp)))
    (covered_mono i1 (run_subset h2))
  obtain ⟨us,out,h4,b4,target⟩ := remove_pos_literal (z := a+1) (l := l)
    (by omega) i3 (covered_mono i2 (run_subset h3))
  refine ⟨ps++qs++rs++us,out,?_,?_,target⟩
  · simp only [run_append,h1,Option.bind_some,h2,h3,h4]
  · simp only [List.length_append]
    omega

theorem inactive_guard_step {db : Formula} {a : Nat} {c : Clause}
    (bd : ∀ k∈c,k.index<a)
    (g : ∀ p∈gateFormula (a+1) (slotGate a none),p∈db)
    (src : Covered [posGuard a c] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤1 ∧ Covered [posGuard (a+1) c] out := by
  apply move_pos_guard (by omega) (fun k hk => Nat.ne_of_lt (bd k hk)) src
  exact singleton_covered (g _ (by simp [slotImp,gateFormula,slotGate]))

theorem slot_guard_step {db : Formula} {a : Nat} {l : Option Literal} {ls : Slots}
    (bd : ∀ k∈(l::ls).filterMap id,k.index<a)
    (g : ∀ p∈gateFormula (a+1) (slotGate a l),p∈db)
    (src : Covered [posGuard a ((l::ls).filterMap id)] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤4 ∧ Covered [posGuard (a+1) (ls.filterMap id)] out := by
  cases l with
  | none =>
    change (∀ k∈ls.filterMap id,k.index<a) at bd
    change Covered [posGuard a (ls.filterMap id)] db at src
    obtain ⟨ss,out,ok,len,cov⟩ := inactive_guard_step bd g src
    exact ⟨ss,out,ok,by omega,cov⟩
  | some l =>
    exact active_guard_step bd g src

theorem slot_guard_tail {db : Formula} {a : Nat} {ls : Slots}
    (bd : ∀ l∈ls.filterMap id,l.index<a)
    (g : ∀ p∈constraints (a+1) (tailGates a ls),p∈db)
    (src : Covered [posGuard a (ls.filterMap id)] db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤4*ls.length ∧
      WirePin out (a+ls.length) true := by
  induction ls generalizing db a with
  | nil => exact ⟨[],db,rfl,by simp,by simpa [posGuard,WirePin,wireUnit] using src⟩
  | cons l ls ih =>
    change ∀ p∈gateFormula (a+1) (slotGate a l)++
      constraints (a+1+1) (tailGates (a+1) ls),p∈db at g
    obtain ⟨ps,mid,ok,len,guard⟩ := slot_guard_step bd
      (fun p hp => g p (List.mem_append_left _ hp)) src
    obtain ⟨qs,out,done,bound,pin⟩ := ih (a := a+1) (db := mid)
      (fun k hk => Nat.lt_trans (bd k (List.mem_filterMap.mpr (by
        obtain ⟨t,ht,e⟩ := List.mem_filterMap.mp hk
        exact ⟨t,List.mem_cons_of_mem _ ht,e⟩))) (by omega))
      (fun p hp => run_subset ok p (g p (List.mem_append_right _ hp))) guard
    refine ⟨ps++qs,out,?_,?_,?_⟩
    · rw [run_append,ok]; exact done
    · simp only [List.length_append,List.length_cons]; omega
    · rw [List.length_cons,show a+(ls.length+1)=a+1+ls.length by omega]
      exact pin

theorem block_pin {db : Formula} {a : Nat} {ls : Slots}
    (bd : ∀ l∈ls.filterMap id,l.index<a)
    (src : Covered [ls.filterMap id] db)
    (g : ∀ p∈constraints a (blockGates a ls),p∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤4*ls.length ∧ WirePin out (a+ls.length) true := by
  apply slot_guard_tail bd _ (singleton_weaken src (fun l hl => List.mem_cons_of_mem _ hl))
  intro p hp
  exact g p (List.mem_append_right _ hp)

/-- All clauses of the actual reduced formula are covered by an
ordinary chronological derivation from the original clauses and the
actual allocated definitions. -/
theorem rows_covered {db : Formula} {a n q : Nat} {rows : SlotRows}
    (le : n≤a) (bd : BooleanPolynomial.Bounded n (clausesOf rows))
    (uniform : ∀ ls∈rows,ls.length=q)
    (src : Covered (clausesOf rows) db)
    (g : ∀ p∈constraints a (rowsGates a rows),p∈db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤4*q*rows.length ∧
      Covered (reduceRows a rows) out := by
  induction rows generalizing a db with
  | nil => exact ⟨[],db,rfl,by simp,by simp [reduceRows,Covered]⟩
  | cons ls rows ih =>
    have head : ∀ l∈ls.filterMap id,l.index<a :=
      fun l hl => Nat.lt_of_lt_of_le (bd _ (by simp [clausesOf]) l hl) le
    have tail : BooleanPolynomial.Bounded n (clausesOf rows) := by
      intro c hc l hl
      exact bd c (by simp [clausesOf] at hc ⊢; exact Or.inr hc) l hl
    change ∀ p∈constraints a (blockGates a ls++rowsGates (a+ls.length+1) rows),p∈db at g
    rw [ExtendedResolution.constraints_append,block_gates_length,←Nat.add_assoc] at g
    obtain ⟨ps,mid,ok,len,pin⟩ := block_pin head
      (fun c hc => src c (by simp at hc; subst c; simp [clausesOf]))
      (fun p hp => g p (List.mem_append_left _ hp))
    obtain ⟨qs,out,done,bound,cov⟩ := ih (a := a+ls.length+1) (db := mid)
      (by omega) tail (fun c hc => uniform c (by simp [hc]))
      (fun c hc => covered_mono src (run_subset ok) c (by simp [clausesOf] at hc ⊢; exact Or.inr hc))
      (fun p hp => run_subset ok p (g p (List.mem_append_right _ hp)))
    refine ⟨ps++qs,out,?_,?_,?_⟩
    · rw [run_append,ok]; exact done
    · rw [List.length_append,List.length_cons,Nat.mul_succ]
      have sz := uniform ls (by simp)
      omega
    · intro c hc
      change c∈blockFormula a ls++reduceRows (a+ls.length+1) rows at hc
      rcases List.mem_append.mp hc with h|h
      · rcases List.mem_append.mp h with h|h
        · exact ⟨c,run_subset done c (run_subset ok c (g c
            (List.mem_append_left _ ((padded_mem _ _ _).mp h)))),fun _ hl => hl⟩
        · exact covered_mono pin (run_subset done) c h
      · exact cov c h

end PvsNP.CNF.WidthThree
