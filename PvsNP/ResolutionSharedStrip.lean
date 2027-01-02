import PvsNP.ResolutionGuardedAccumulators
import PvsNP.BooleanPCClauseWires

/-! A stripped clause accumulator reuses the already allocated
literal-falsity wires of its full parent. Only nonpivot occurrences
allocate a new AND gate. The guarded relation is transported through
the actual conservative gate constraints at constant width. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (Gate WellFormed constraints gateFormula Model)
open BooleanPolynomial.Calculus.Closure
  (boundedWidth clauseTail clauseWire literalGate joinGate falseWord)
open VariableElimination (strip)

def sharedStripGates (x p s fresh : Nat) : Clause→List PvsNP.CircuitCNF.Gate
  | [] => []
  | l::c =>
    if l.index=x then sharedStripGates x (p+2) s fresh c
    else andGate s (p+1)::sharedStripGates x (p+2) fresh (fresh+1) c

def sharedStripWire (x s fresh : Nat) : Clause→Nat
  | [] => s
  | l::c => if l.index=x then sharedStripWire x s fresh c
    else sharedStripWire x fresh (fresh+1) c

theorem shared_strip_length (x p s fresh : Nat) (c : Clause) :
    (sharedStripGates x p s fresh c).length=(strip x c).length := by
  induction c generalizing p s fresh with
  | nil => rfl
  | cons l c ih =>
    by_cases e : l.index=x
    · simp [sharedStripGates,strip,e,ih]
    · simp [sharedStripGates,strip,e,ih]

theorem shared_strip_wf {x p s fresh : Nat} {c : Clause}
    (pf : p+2*c.length<fresh) (sf : s<fresh) :
    WellFormed fresh (sharedStripGates x p s fresh c) := by
  induction c generalizing p s fresh with
  | nil => trivial
  | cons l c ih =>
    have next : p+2+2*c.length<fresh := by simp at pf; omega
    by_cases e : l.index=x
    · simpa [sharedStripGates,e] using ih next sf
    · simp only [sharedStripGates,e,ite_false,WellFormed,andGate,PvsNP.CircuitCNF.Gate.valid]
      exact ⟨⟨sf,by omega⟩,ih (by omega) (by omega)⟩

theorem shared_strip_wire_bound {x p s fresh : Nat} {c : Clause} (sf : s<fresh) :
    sharedStripWire x s fresh c<fresh+(sharedStripGates x p s fresh c).length := by
  induction c generalizing p s fresh with
  | nil => simpa [sharedStripWire,sharedStripGates]
  | cons l c ih =>
    by_cases e : l.index=x
    · simpa [sharedStripWire,sharedStripGates,e] using ih (p := p+2) sf
    · have h := ih (p := p+2) (s := fresh) (fresh := fresh+1) (by omega)
      simp [sharedStripWire,sharedStripGates,e] at h ⊢
      omega

theorem full_tail_constraints_cons (p : Nat) (l : Literal) (c : Clause) :
    constraints (p+1) (clauseTail p (l::c))=
      gateFormula (p+1) (literalGate l)++
      gateFormula (p+2) (andGate p (p+1))++
      constraints (p+2+1) (clauseTail (p+2) c) := by
  simp [clauseTail,constraints,andGate,joinGate,List.append_assoc,Nat.add_assoc]

/-- Every step preserves the guarded relation between the old full
parent and its newly allocated stripped accumulator. No full
parent clause is used as a proof row. -/
theorem shared_strip_replay {W x p s fresh : Nat} {b : Bool}
    {c : Clause} {db : Formula}
    (prior : boundedWidth W db) (kw : 6≤W)
    (xp : x<p) (ps : p+2*c.length<s) (sf : s<fresh)
    (sign : ∀ l∈c,l.index=x→l.positive=b)
    (guard : Covered [guardedAcc x b s p] db)
    (full : ∀ q∈constraints (p+1) (clauseTail p c),q∈db)
    (reduced : ∀ q∈constraints fresh (sharedStripGates x p s fresh c),q∈db) :
    ∃ ss out,run db ss=some out ∧ boundedWidth W out ∧
      Covered [guardedAcc x b (sharedStripWire x s fresh c) (clauseWire p c)] out ∧
      ss.length≤64*c.length := by
  induction c generalizing db p s fresh with
  | nil =>
    exact ⟨[],db,rfl,prior,by simpa [sharedStripWire,clauseWire] using guard,by simp⟩
  | cons l c ih =>
    have next : p+2+2*c.length<s := by simp at ps; omega
    have source : ∀ q∈constraints (p+2+1) (clauseTail (p+2) c),q∈db := by
      intro q hq
      exact full q (by rw [full_tail_constraints_cons]; exact List.mem_append_right _ hq)
    have gate1 : ∀ q∈gateFormula (p+1) (literalGate l),q∈db := by
      intro q hq
      exact full q (by rw [full_tail_constraints_cons]; exact List.mem_append_left _ (List.mem_append_left _ hq))
    have gate2 : ∀ q∈gateFormula (p+2) (andGate p (p+1)),q∈db := by
      intro q hq
      exact full q (by rw [full_tail_constraints_cons]; exact List.mem_append_left _ (List.mem_append_right _ hq))
    have sg : ∀ v∈c,v.index=x→v.positive=b := fun v hv => sign v (by simp [hv])
    have wire : clauseWire p (l::c)=clauseWire (p+2) c := by
      simp [clauseWire,Nat.mul_add]
      omega
    by_cases e : l.index=x
    · have lit : l=⟨x,b⟩ := by
        have ls := sign l (by simp) e
        cases l
        simp_all
      have cov : Covered (pivotAdvance x b s p (p+1) (p+2)) db := by
        intro q hq
        unfold pivotAdvance at hq
        rcases List.mem_append.mp hq with old|g
        · rcases List.mem_append.mp old with g|g
          · exact guard q g
          · rw [←lit] at g
            exact ⟨q,gate1 q g,fun _ h => h⟩
        · exact ⟨q,gate2 q g,fun _ h => h⟩
      obtain ⟨ts,u,ok,ng,len,uw⟩ := pivot_advance_proof prior (by omega : 5≤W) cov
        (by omega) (by omega) (by omega)
      have red : ∀ q∈constraints fresh (sharedStripGates x (p+2) s fresh c),q∈u := by
        intro q hq
        exact run_subset ok q (reduced q (by simpa [sharedStripGates,e] using hq))
      obtain ⟨ss,out,done,ow,final,bound⟩ := ih uw (by omega) next sf sg ng
        (fun q hq => run_subset ok q (source q hq)) red
      refine ⟨ts++ss,out,?_,ow,?_,?_⟩
      · rw [run_append,ok]
        exact done
      · simpa [sharedStripWire,e,wire] using final
      · simp only [List.length_append,List.length_cons,Nat.mul_succ]
        omega
    · have extra : ∀ q∈gateFormula fresh (andGate s (p+1)),q∈db := by
        intro q hq
        apply reduced
        simp only [sharedStripGates,e,ite_false,constraints]
        exact List.mem_append_left _ hq
      have cov : Covered (pairAdvance x b s p (p+1) fresh (p+2)) db := by
        intro q hq
        unfold pairAdvance at hq
        rcases List.mem_append.mp hq with old|g
        · rcases List.mem_append.mp old with old|g
          · exact guard q old
          · exact ⟨q,extra q g,fun _ h => h⟩
        · exact ⟨q,gate2 q g,fun _ h => h⟩
      obtain ⟨ts,u,ok,ng,len,uw⟩ := pair_advance_proof prior kw cov
        (by omega) (by omega) (by omega)
      have red : ∀ q∈constraints (fresh+1) (sharedStripGates x (p+2) fresh (fresh+1) c),q∈u := by
        intro q hq
        apply run_subset ok q
        apply reduced
        simp only [sharedStripGates,e,ite_false,constraints]
        exact List.mem_append_right _ hq
      obtain ⟨ss,out,done,ow,final,bound⟩ := ih uw (by omega) (by omega) (by omega) sg ng
        (fun q hq => run_subset ok q (source q hq)) red
      refine ⟨ts++ss,out,?_,ow,?_,?_⟩
      · rw [run_append,ok]
        exact done
      · simpa [sharedStripWire,e,wire] using final
      · simp only [List.length_append,List.length_cons,Nat.mul_succ]
        omega


/-- The shared accumulator is semantically the falsity of the
pivot-stripped parent under the actual gate models. -/
theorem shared_strip_model {x p s fresh : Nat} {c : Clause} {a : Nat→Bool}
    (full : Model a (constraints (p+1) (clauseTail p c)))
    (reduced : Model a (constraints fresh (sharedStripGates x p s fresh c))) :
    a (sharedStripWire x s fresh c)=(a s && falseWord a (strip x c)) := by
  induction c generalizing p s fresh with
  | nil => simp [sharedStripWire,falseWord,strip]
  | cons l c ih =>
    rw [full_tail_constraints_cons,PvsNP.CircuitCNF.model_append,PvsNP.CircuitCNF.model_append,
      PvsNP.CircuitCNF.gate_correct,PvsNP.CircuitCNF.gate_correct] at full
    obtain ⟨⟨lit,_⟩,tail⟩ := full
    by_cases e : l.index=x
    · have red : Model a (constraints fresh (sharedStripGates x (p+2) s fresh c)) := by
        simpa [sharedStripGates,e] using reduced
      simpa [sharedStripWire,strip,e] using ih tail red
    · simp only [sharedStripGates,e,ite_false,constraints,PvsNP.CircuitCNF.model_append,
        PvsNP.CircuitCNF.gate_correct] at reduced
      obtain ⟨join,red⟩ := reduced
      change a (p+1)= !(a l.index==l.positive) at lit
      change a fresh=(a s && a (p+1)) at join
      have h := ih tail red
      rw [join,lit] at h
      simpa [sharedStripWire,strip,e,falseWord,Bool.and_assoc] using h

def sharedParentGates (x p fresh : Nat) (c : Clause) : List PvsNP.CircuitCNF.Gate :=
  .constant true::sharedStripGates x p fresh (fresh+1) c

def sharedParentWire (x fresh : Nat) (c : Clause) : Nat :=
  sharedStripWire x fresh (fresh+1) c

theorem shared_parent_length (x p fresh : Nat) (c : Clause) :
    (sharedParentGates x p fresh c).length=1+(strip x c).length := by
  simp [sharedParentGates,shared_strip_length,Nat.add_comm]

theorem shared_parent_wf {x p fresh : Nat} {c : Clause} (pf : p+2*c.length<fresh) :
    WellFormed fresh (sharedParentGates x p fresh c) :=
  ⟨trivial,shared_strip_wf (by omega) (by omega)⟩

theorem shared_parent_model {x p fresh : Nat} {c : Clause} {a : Nat→Bool}
    (full : Model a (constraints (p+1) (clauseTail p c)))
    (reduced : Model a (constraints fresh (sharedParentGates x p fresh c))) :
    a (sharedParentWire x fresh c)=falseWord a (strip x c) := by
  simp only [sharedParentGates,constraints,PvsNP.CircuitCNF.model_append,PvsNP.CircuitCNF.gate_correct] at reduced
  have h := shared_strip_model full reduced.2
  have ht : a fresh=true := reduced.1
  simpa [sharedParentWire,ht] using h


/-- Complete parent-strip link. One fresh true constant and one
AND gate per nonpivot occurrence suffice. A covered negative unit
on the full parent's falsity wire yields the required two-literal
guarded clause at width six, even with repeated pivot occurrences. -/
theorem shared_parent_release {W x p fresh : Nat} {b : Bool}
    {c : Clause} {db : Formula}
    (prior : boundedWidth W db) (kw : 6≤W) (xp : x<p)
    (pf : p+2*c.length<fresh) (sign : ∀ l∈c,l.index=x→l.positive=b)
    (base : Covered [unitBit p true] db)
    (full : ∀ q∈constraints (p+1) (clauseTail p c),q∈db)
    (reduced : ∀ q∈constraints fresh (sharedParentGates x p fresh c),q∈db)
    (pin : Covered [unitBit (clauseWire p c) false] db) :
    ∃ ss out,run db ss=some out ∧ boundedWidth W out ∧
      Covered [guardFree x b (sharedParentWire x fresh c)] out ∧
      ss.length≤64*c.length+7 := by
  have guard : Covered [guardedAcc x b fresh p] db :=
    singleton_weaken base (by intro l hl; simp [unitBit] at hl; simp [guardedAcc,hl])
  have red : ∀ q∈constraints (fresh+1) (sharedStripGates x p fresh (fresh+1) c),q∈db := by
    intro q hq
    exact reduced q (by simp only [sharedParentGates,constraints]; exact List.mem_append_right _ hq)
  obtain ⟨ss,u,ok,uw,g,len⟩ := shared_strip_replay prior kw xp pf (by omega) sign guard full red
  have cov : Covered [guardedAcc x b (sharedParentWire x fresh c) (clauseWire p c),
      unitBit (clauseWire p c) false] u := by
    intro q hq
    simp at hq
    rcases hq with rfl|rfl
    · exact g _ (by simp [sharedParentWire])
    · exact covered_mono pin (run_subset ok) _ (by simp)
  have ge : fresh≤sharedParentWire x fresh c := by
    unfold sharedParentWire
    have h (s next : Nat) (c : Clause) (sf : fresh≤s) (nf : fresh≤next) :
        fresh≤sharedStripWire x s next c := by
      induction c generalizing s next with
      | nil => exact sf
      | cons l c ih =>
        by_cases e : l.index=x
        · simpa [sharedStripWire,e] using ih s next sf nf
        · simpa [sharedStripWire,e] using ih next (next+1) nf (by omega)
    exact h _ _ _ (by omega) (by omega)
  obtain ⟨ts,out,done,final,steps,ow⟩ := guard_release_proof uw (by omega : 3≤W) cov (by omega)
  refine ⟨ss++ts,out,?_,ow,final,?_⟩
  · rw [run_append,ok]
    exact done
  · simp only [List.length_append]
    omega

end PvsNP.CNF.ResolutionProof
