import PvsNP.ResolutionSubsumptionTransport

/-! Proof-producing local wire identities. The semantic Boolean
identities are discharged once for fixed gadgets. The resulting
numbered resolution proofs use only actually allocated truth-table
constraints, even with ambient premises represented by subclauses. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (WellFormed constraints)
open VariableElimination (holds)

def wireClause (i j : Nat) (b : Bool) : Clause := [⟨i,!b⟩,⟨j,b⟩]

theorem equality_entails {f : Formula} {i j : Nat}
    (eq : ∀ a : Nat→Bool,Residual.satisfies a f → a i=a j) (b : Bool) :
    ∀ a : Nat→Bool,Residual.satisfies a f → holds a (wireClause i j b) := by
  intro a h
  have e := eq a h
  cases v : a i <;> cases b
  · exact ⟨⟨j,false⟩,by simp [wireClause],e.symm.trans v⟩
  · exact ⟨⟨i,false⟩,by simp [wireClause],v⟩
  · exact ⟨⟨i,true⟩,by simp [wireClause],v⟩
  · exact ⟨⟨j,true⟩,by simp [wireClause],e.symm.trans v⟩

theorem equality_target_falsifiable {i j : Nat} (ne : i≠j) (b : Bool) :
    ∃ a : Nat→Bool,∀ l∈wireClause i j b,a l.index≠l.positive := by
  refine ⟨fun x => if x=i then b else !b,?_⟩
  intro l hl
  simp [wireClause] at hl
  rcases hl with rfl|rfl
  · cases b <;> simp
  · have n : j≠i := Ne.symm ne
    cases b <;> simp [n]

/-- Equality is represented by both implication clauses; a stronger
subclause is sufficient for all subsequent local proof embeddings. -/
theorem equality_covered {k C i j : Nat} {r : Nat→Nat} {f db : Formula}
    (inj : InjectiveBelow k r) (bd : BooleanPolynomial.Bounded k f) (cnt : f.length≤C)
    (covered : Covered (rename r f) db) (ne : i≠j)
    (eq : ∀ a : Nat→Bool,Residual.satisfies a f → a i=a j) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps C k ∧
      Covered [wireClause (r i) (r j) true,wireClause (r i) (r j) false] out := by
  obtain ⟨ps,u,p,pu,pm,subp,pl⟩ := embed_covered_consequence inj bd cnt covered
    (equality_entails eq true) (equality_target_falsifiable ne true)
  have cu := covered_mono covered (run_subset pu)
  obtain ⟨qs,v,q,qv,qm,subq,ql⟩ := embed_covered_consequence inj bd cnt cu
    (equality_entails eq false) (equality_target_falsifiable ne false)
  refine ⟨ps++qs,v,?_,?_,?_⟩
  · rw [run_append,pu]
    exact qv
  · simp only [List.length_append]
    omega
  · intro c hc
    simp at hc
    rcases hc with rfl|rfl
    · exact ⟨p,run_subset qv p pm,by simpa [wireClause,renameLit] using subp⟩
    · exact ⟨q,qm,by simpa [wireClause,renameLit] using subq⟩

structure WireGadget where
  inputs : Nat
  gates : List PvsNP.CircuitCNF.Gate
  lhs : Nat
  rhs : Nat

def WireGadget.width (g : WireGadget) : Nat := g.inputs+g.gates.length

def WireGadget.formula (g : WireGadget) : Formula := constraints g.inputs g.gates

def WireGadget.Valid (g : WireGadget) : Prop :=
  WellFormed g.inputs g.gates ∧ g.lhs<g.width ∧ g.rhs<g.width ∧ g.lhs≠g.rhs

def WireGadget.Identity (g : WireGadget) : Prop :=
  ∀ a : Nat→Bool, PvsNP.CircuitCNF.run g.inputs a g.gates g.lhs=PvsNP.CircuitCNF.run g.inputs a g.gates g.rhs

theorem gadget_entails {g : WireGadget} (eq : g.Identity) :
    ∀ a : Nat→Bool,Residual.satisfies a g.formula → a g.lhs=a g.rhs := by
  intro a h
  have fixed := PvsNP.CircuitCNF.model_run g.inputs a g.gates h
  simpa [fixed] using eq a

theorem gadget_local_proof {g : WireGadget} {r : Nat→Nat} {db : Formula}
    (valid : g.Valid) (eq : g.Identity) (inj : InjectiveBelow g.width r)
    (covered : Covered (rename r g.formula) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps (4*g.gates.length) g.width ∧
      Covered [wireClause (r g.lhs) (r g.rhs) true,wireClause (r g.lhs) (r g.rhs) false] out := by
  have bd : BooleanPolynomial.Bounded g.width g.formula :=
    BooleanPolynomial.Calculus.Closure.constraints_bounded valid.1 (Nat.le_refl _)
  exact equality_covered inj bd (PvsNP.CircuitCNF.constraints_clauses _ _) covered valid.2.2.2 (gadget_entails eq)

def xorGate (i j : Nat) : PvsNP.CircuitCNF.Gate := .binary i j Bool.xor
def andGate (i j : Nat) : PvsNP.CircuitCNF.Gate := .binary i j (· && ·)
def notGate (i : Nat) : PvsNP.CircuitCNF.Gate := .unary i (! ·)

def xorComm : WireGadget := ⟨2,[xorGate 0 1,xorGate 1 0],2,3⟩
def xorAssoc : WireGadget := ⟨3,[xorGate 0 1,xorGate 3 2,xorGate 1 2,xorGate 0 5],4,6⟩
def xorCancel : WireGadget := ⟨2,[xorGate 0 1,xorGate 2 1],3,0⟩
def xorSelf : WireGadget := ⟨1,[xorGate 0 0,.constant false],1,2⟩
def andComm : WireGadget := ⟨2,[andGate 0 1,andGate 1 0],2,3⟩
def andAssoc : WireGadget := ⟨3,[andGate 0 1,andGate 3 2,andGate 1 2,andGate 0 5],4,6⟩
def andIdem : WireGadget := ⟨1,[andGate 0 0],1,0⟩
def distribute : WireGadget :=
  ⟨3,[xorGate 1 2,andGate 0 3,andGate 0 1,andGate 0 2,xorGate 5 6],4,7⟩
def negativeDistribute : WireGadget :=
  ⟨3,[notGate 0,xorGate 1 2,andGate 3 4,andGate 3 1,andGate 3 2,xorGate 6 7],5,8⟩

theorem xor_comm_valid : xorComm.Valid := by
  simp [WireGadget.Valid,WireGadget.width,xorComm,xorGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]
theorem xor_assoc_valid : xorAssoc.Valid := by
  simp [WireGadget.Valid,WireGadget.width,xorAssoc,xorGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]
theorem xor_cancel_valid : xorCancel.Valid := by
  simp [WireGadget.Valid,WireGadget.width,xorCancel,xorGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]
theorem xor_self_valid : xorSelf.Valid := by
  simp [WireGadget.Valid,WireGadget.width,xorSelf,xorGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]
theorem and_comm_valid : andComm.Valid := by
  simp [WireGadget.Valid,WireGadget.width,andComm,andGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]
theorem and_assoc_valid : andAssoc.Valid := by
  simp [WireGadget.Valid,WireGadget.width,andAssoc,andGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]
theorem and_idem_valid : andIdem.Valid := by
  simp [WireGadget.Valid,WireGadget.width,andIdem,andGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]
theorem distribute_valid : distribute.Valid := by
  simp [WireGadget.Valid,WireGadget.width,distribute,xorGate,andGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]
theorem negative_distribute_valid : negativeDistribute.Valid := by
  simp [WireGadget.Valid,WireGadget.width,negativeDistribute,xorGate,andGate,notGate,WellFormed,PvsNP.CircuitCNF.Gate.valid]

theorem xor_comm_identity : xorComm.Identity := by
  intro a
  simp [xorComm,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,xorGate,PvsNP.CircuitCNF.Gate.eval] <;>
  cases a 0 <;> cases a 1 <;> rfl

theorem xor_assoc_identity : xorAssoc.Identity := by
  intro a
  simp [xorAssoc,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,xorGate,PvsNP.CircuitCNF.Gate.eval] <;>
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

theorem xor_cancel_identity : xorCancel.Identity := by
  intro a
  simp [xorCancel,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,xorGate,PvsNP.CircuitCNF.Gate.eval] <;>
  cases a 0 <;> cases a 1 <;> rfl

theorem xor_self_identity : xorSelf.Identity := by
  intro a
  simp [xorSelf,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,xorGate,PvsNP.CircuitCNF.Gate.eval]

theorem and_comm_identity : andComm.Identity := by
  intro a
  simp [andComm,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,andGate,PvsNP.CircuitCNF.Gate.eval] <;>
  cases a 0 <;> cases a 1 <;> rfl

theorem and_assoc_identity : andAssoc.Identity := by
  intro a
  simp [andAssoc,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,andGate,PvsNP.CircuitCNF.Gate.eval] <;>
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

theorem and_idem_identity : andIdem.Identity := by
  intro a
  simp [andIdem,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,andGate,PvsNP.CircuitCNF.Gate.eval]

theorem distribute_identity : distribute.Identity := by
  intro a
  simp [distribute,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,xorGate,andGate,PvsNP.CircuitCNF.Gate.eval] <;>
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

theorem negative_distribute_identity : negativeDistribute.Identity := by
  intro a
  simp [negativeDistribute,PvsNP.CircuitCNF.run,PvsNP.CircuitCNF.write,xorGate,andGate,notGate,PvsNP.CircuitCNF.Gate.eval] <;>
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

def gadgets : List WireGadget :=
  [xorComm,xorAssoc,xorCancel,xorSelf,andComm,andAssoc,andIdem,distribute,negativeDistribute]

theorem gadgets_valid {g : WireGadget} (h : g∈gadgets) : g.Valid ∧ g.Identity := by
  simp [gadgets] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨xor_comm_valid,xor_comm_identity⟩
  · exact ⟨xor_assoc_valid,xor_assoc_identity⟩
  · exact ⟨xor_cancel_valid,xor_cancel_identity⟩
  · exact ⟨xor_self_valid,xor_self_identity⟩
  · exact ⟨and_comm_valid,and_comm_identity⟩
  · exact ⟨and_assoc_valid,and_assoc_identity⟩
  · exact ⟨and_idem_valid,and_idem_identity⟩
  · exact ⟨distribute_valid,distribute_identity⟩
  · exact ⟨negative_distribute_valid,negative_distribute_identity⟩

theorem fixed_gadget_proof {g : WireGadget} {r : Nat→Nat} {db : Formula}
    (h : g∈gadgets) (inj : InjectiveBelow g.width r) (covered : Covered (rename r g.formula) db) :
    ∃ ss out,run db ss=some out ∧ ss.length≤2*localSteps (4*g.gates.length) g.width ∧
      Covered [wireClause (r g.lhs) (r g.rhs) true,wireClause (r g.lhs) (r g.rhs) false] out :=
  gadget_local_proof (gadgets_valid h).1 (gadgets_valid h).2 inj covered

end PvsNP.CNF.ResolutionProof
