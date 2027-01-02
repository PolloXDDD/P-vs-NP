import PvsNP.ResolutionSharedStrip

/-! A complete local resolution step at constant width with named
parent falsities. The new output is an AND of shared stripped
chains, not yet a canonical full clause chain for subsequent steps. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (WellFormed constraints gateFormula Model)
open BooleanPolynomial.Calculus.Closure (boundedWidth clauseTail clauseWire falseWord wf_append false_word_append)
open VariableElimination (strip resolve)

def joinMiddle (x pStart fresh : Nat) (p : Clause) : Nat :=
  fresh+(sharedParentGates x pStart fresh p).length

def joinOutput (x pStart qStart fresh : Nat) (p q : Clause) : Nat :=
  let mid := joinMiddle x pStart fresh p
  mid+(sharedParentGates x qStart mid q).length

def sharedResolveGates (x pStart qStart fresh : Nat) (p q : Clause) : List PvsNP.CircuitCNF.Gate :=
  let mid := joinMiddle x pStart fresh p
  sharedParentGates x pStart fresh p++sharedParentGates x qStart mid q++
    [andGate (sharedParentWire x fresh p) (sharedParentWire x mid q)]

theorem shared_resolve_length (x pStart qStart fresh : Nat) (p q : Clause) :
    (sharedResolveGates x pStart qStart fresh p q).length=3+(resolve x p q).length := by
  simp [sharedResolveGates,shared_parent_length,resolve]
  omega

theorem parent_wire_bound (x p fresh : Nat) (c : Clause) :
    sharedParentWire x fresh c<fresh+(sharedParentGates x p fresh c).length := by
  have h := shared_strip_wire_bound (x := x) (p := p) (s := fresh) (fresh := fresh+1) (c := c) (by omega)
  simpa [sharedParentWire,sharedParentGates,Nat.add_assoc,Nat.add_comm] using h

theorem shared_resolve_wf {x pStart qStart fresh : Nat} {p q : Clause}
    (pb : pStart+2*p.length<fresh) (qb : qStart+2*q.length<fresh) :
    WellFormed fresh (sharedResolveGates x pStart qStart fresh p q) := by
  let mid := joinMiddle x pStart fresh p
  let a := sharedParentGates x pStart fresh p
  let b := sharedParentGates x qStart mid q
  have ml : fresh≤mid := by simp [mid,joinMiddle]
  have wa := shared_parent_wf (x := x) pb
  have wb := shared_parent_wf (x := x) (fresh := mid) (by omega : qStart+2*q.length<mid)
  have u := parent_wire_bound x pStart fresh p
  have v := parent_wire_bound x qStart mid q
  change WellFormed fresh (a++b++[andGate (sharedParentWire x fresh p) (sharedParentWire x mid q)])
  have wab := wf_append wa wb
  apply wf_append wab
  change (sharedParentWire x fresh p<fresh+(a++b).length ∧
    sharedParentWire x mid q<fresh+(a++b).length) ∧ True
  simp only [List.length_append]
  change sharedParentWire x fresh p<fresh+a.length at u
  change sharedParentWire x mid q<mid+b.length at v
  have e : mid=fresh+a.length := rfl
  exact ⟨⟨by omega,by omega⟩,trivial⟩

theorem shared_resolve_constraints (x pStart qStart fresh : Nat) (p q : Clause) :
    constraints fresh (sharedResolveGates x pStart qStart fresh p q)=
      constraints fresh (sharedParentGates x pStart fresh p)++
      constraints (joinMiddle x pStart fresh p)
        (sharedParentGates x qStart (joinMiddle x pStart fresh p) q)++
      gateFormula (joinOutput x pStart qStart fresh p q)
        (andGate (sharedParentWire x fresh p) (sharedParentWire x (joinMiddle x pStart fresh p) q)) := by
  simp [sharedResolveGates,ExtendedResolution.constraints_append,joinMiddle,joinOutput,constraints,Nat.add_assoc]

theorem shared_resolve_model {x pStart qStart fresh : Nat} {p q : Clause} {a : Nat→Bool}
    (pm : Model a (constraints (pStart+1) (clauseTail pStart p)))
    (qm : Model a (constraints (qStart+1) (clauseTail qStart q)))
    (gm : Model a (constraints fresh (sharedResolveGates x pStart qStart fresh p q))) :
    a (joinOutput x pStart qStart fresh p q)=falseWord a (resolve x p q) := by
  rw [shared_resolve_constraints,PvsNP.CircuitCNF.model_append,PvsNP.CircuitCNF.model_append,
    PvsNP.CircuitCNF.gate_correct] at gm
  obtain ⟨⟨aModel,bModel⟩,zModel⟩ := gm
  have aVal := shared_parent_model pm aModel
  have bVal := shared_parent_model qm bModel
  change a (joinOutput x pStart qStart fresh p q)=
    (a (sharedParentWire x fresh p) && a (sharedParentWire x (joinMiddle x pStart fresh p) q)) at zModel
  rw [zModel,aVal,bVal,resolve,false_word_append]

/-- Actual constant-width numbered proof of a negative unit on the
new resolvent wire. Gate allocation is linear in the two stripped
parent lengths; resolution count is linear in the full parent
lengths. No source clause is assumed as a new axiom. -/
theorem shared_resolve_proof {W x pStart qStart fresh : Nat} {p q : Clause} {db : Formula}
    (prior : boundedWidth W db) (kw : 6≤W) (xp : x<pStart) (xq : x<qStart)
    (pb : pStart+2*p.length<fresh) (qb : qStart+2*q.length<fresh)
    (valid : valid x p q=true)
    (pbase : Covered [unitBit pStart true] db) (qbase : Covered [unitBit qStart true] db)
    (pfull : ∀ c∈constraints (pStart+1) (clauseTail pStart p),c∈db)
    (qfull : ∀ c∈constraints (qStart+1) (clauseTail qStart q),c∈db)
    (pout : Covered [unitBit (clauseWire pStart p) false] db)
    (qout : Covered [unitBit (clauseWire qStart q) false] db)
    (newGates : ∀ c∈constraints fresh (sharedResolveGates x pStart qStart fresh p q),c∈db) :
    ∃ ss out,run db ss=some out ∧ boundedWidth W out ∧
      Covered [unitBit (joinOutput x pStart qStart fresh p q) false] out ∧
      ss.length≤64*(p.length+q.length)+29 := by
  let mid := joinMiddle x pStart fresh p
  have midle : fresh≤mid := by simp [mid,joinMiddle]
  obtain ⟨_,pn,_,qp⟩ := (valid_iff _ _ _).mp valid
  have ps : ∀ l∈p,l.index=x→l.positive=true := by
    intro l hl e
    cases b : l.positive
    · exact False.elim ((VariableElimination.has_false _ _ _).mp pn ⟨l,hl,e,b⟩)
    · rfl
  have qs : ∀ l∈q,l.index=x→l.positive=false := by
    intro l hl e
    cases b : l.positive
    · rfl
    · exact False.elim ((VariableElimination.has_false _ _ _).mp qp ⟨l,hl,e,b⟩)
  have pg : ∀ c∈constraints fresh (sharedParentGates x pStart fresh p),c∈db := by
    intro c hc
    apply newGates
    rw [shared_resolve_constraints]
    exact List.mem_append_left _ (List.mem_append_left _ hc)
  have qg : ∀ c∈constraints mid (sharedParentGates x qStart mid q),c∈db := by
    intro c hc
    apply newGates
    rw [shared_resolve_constraints]
    exact List.mem_append_left _ (List.mem_append_right _ hc)
  have zg : ∀ c∈gateFormula (joinOutput x pStart qStart fresh p q)
      (andGate (sharedParentWire x fresh p) (sharedParentWire x mid q)),c∈db := by
    intro c hc
    apply newGates
    rw [shared_resolve_constraints]
    exact List.mem_append_right _ hc
  obtain ⟨a,u,au,uw,pc,al⟩ := shared_parent_release prior kw xp pb ps pbase pfull pg pout
  obtain ⟨b,v,bv,vw,qc,bl⟩ := shared_parent_release uw kw xq (by omega : qStart+2*q.length<mid)
    qs (covered_mono qbase (run_subset au))
    (fun c hc => run_subset au c (qfull c hc))
    (fun c hc => run_subset au c (qg c hc)) (covered_mono qout (run_subset au))
  have jcov : Covered (guardJoin x (sharedParentWire x fresh p) (sharedParentWire x mid q)
      (joinOutput x pStart qStart fresh p q)) v := by
    intro c hc
    unfold guardJoin at hc
    rcases List.mem_append.mp hc with h|h
    · simp at h
      rcases h with rfl|rfl
      · exact covered_mono pc (run_subset bv) _ (by simp)
      · exact qc _ (by simp)
    · exact ⟨c,run_subset bv c (run_subset au c (zg c h)),fun _ hm => hm⟩
  obtain ⟨ss,out,ok,fin,len,ow⟩ := guard_join_proof vw (by omega : 4≤W) jcov
  refine ⟨a++b++ss,out,?_,ow,fin,?_⟩
  · rw [run_append,run_append,au]
    simp [bv,ok]
  · simp only [List.length_append,Nat.mul_add]
    omega

end PvsNP.CNF.ResolutionProof
