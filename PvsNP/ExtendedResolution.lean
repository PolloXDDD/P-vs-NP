import PvsNP.BooleanPCResolutionCanonicalSize
import PvsNP.ResolutionComplete

/-! Extended-resolution certificates with explicit finite truth tables.
The checker accepts only fresh, ordered definitions and an ordinary
numbered resolution refutation of the resulting conservative CNF.
No extra arbitrary premise or SAT oracle is part of a declaration. -/
set_option autoImplicit false
namespace PvsNP.CNF.ExtendedResolution
open PvsNP.CircuitCNF (Gate WellFormed Model constraints run)
open BooleanPolynomial (Bounded)
open BooleanPolynomial.Calculus.Closure (model_agree extension_cnf_bounded)

structure GateRecord where
  arity : Nat
  left : Nat
  right : Nat
  table : Nat
  deriving DecidableEq, Repr

/-- Entries are in binary input order, least significant bit first.
All records, including unused coordinates, have explicit encodings. -/
def GateRecord.gate (r : GateRecord) : Gate :=
  match r.arity with
  | 0 => .constant (r.table.testBit 0)
  | 1 => .unary r.left fun b => r.table.testBit (if b then 1 else 0)
  | _ => .binary r.left r.right fun a b =>
    r.table.testBit ((if a then 2 else 0)+(if b then 1 else 0))

def GateRecord.valid (n : Nat) (r : GateRecord) : Bool :=
  match r.arity with
  | 0 => r.left==0 && r.right==0 && r.table<2
  | 1 => r.left<n && r.right==0 && r.table<4
  | 2 => r.left<n && r.right<n && r.table<16
  | _ => false

def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- Every abstract one-, two-, or four-entry table has a finite record. -/
def gateRecord : Gate → GateRecord
  | .constant b => ⟨0,0,0,boolNat b⟩
  | .unary i f => ⟨1,i,0,boolNat (f false)+2*boolNat (f true)⟩
  | .binary i j f => ⟨2,i,j,boolNat (f false false)+2*boolNat (f false true)+
      4*boolNat (f true false)+8*boolNat (f true true)⟩

theorem gate_record_exact (g : Gate) : (gateRecord g).gate=g := by
  cases g with
  | constant b => cases b <;> rfl
  | unary i f =>
    simp only [gateRecord,GateRecord.gate]
    apply congrArg (Gate.unary i)
    funext a
    cases a <;> cases e0 : f false <;> cases e1 : f true <;>
      simp [boolNat,Nat.testBit]
  | binary i j f =>
    simp only [gateRecord,GateRecord.gate]
    apply congrArg (Gate.binary i j)
    funext a b
    cases a <;> cases b <;> cases e00 : f false false <;> cases e01 : f false true <;>
      cases e10 : f true false <;> cases e11 : f true true <;>
      simp [boolNat,Nat.testBit]

theorem gate_record_valid {n : Nat} {g : Gate} (v : g.valid n) :
    (gateRecord g).valid n=true := by
  cases g with
  | constant b => cases b <;> rfl
  | unary i f =>
    cases e0 : f false <;> cases e1 : f true <;>
      simp [gateRecord,GateRecord.valid,boolNat,Gate.valid,e0,e1] at v ⊢ <;> exact v
  | binary i j f =>
    cases e00 : f false false <;> cases e01 : f false true <;>
      cases e10 : f true false <;> cases e11 : f true true <;>
      simp [gateRecord,GateRecord.valid,boolNat,Gate.valid,e00,e01,e10,e11] at v ⊢ <;> exact v

theorem record_valid_gate {n : Nat} {r : GateRecord} (h : r.valid n=true) :
    r.gate.valid n := by
  rcases r with ⟨a,i,j,t⟩
  cases a with
  | zero => trivial
  | succ a =>
    cases a with
    | zero =>
      simp [GateRecord.valid,GateRecord.gate,Gate.valid] at h ⊢
      exact h.1.1
    | succ a =>
      cases a with
      | zero =>
        simp [GateRecord.valid,GateRecord.gate,Gate.valid] at h ⊢
        exact h.1
      | succ a => simp [GateRecord.valid] at h

def recordsValid (n : Nat) : List GateRecord → Bool
  | [] => true
  | r::rs => r.valid n && recordsValid (n+1) rs

theorem records_well_formed {n : Nat} {rs : List GateRecord} (h : recordsValid n rs=true) :
    WellFormed n (rs.map GateRecord.gate) := by
  induction rs generalizing n with
  | nil => trivial
  | cons r rs ih =>
    simp only [recordsValid,Bool.and_eq_true] at h
    exact ⟨record_valid_gate h.1,ih h.2⟩

theorem records_of_gates {n : Nat} {gs : List Gate} (wf : WellFormed n gs) :
    recordsValid n (gs.map gateRecord)=true := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih =>
    simp [recordsValid,gate_record_valid wf.1,ih wf.2]

theorem gates_of_records (gs : List Gate) : (gs.map gateRecord).map GateRecord.gate=gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [gate_record_exact,ih]

theorem constraints_append (n : Nat) (gs hs : List Gate) :
    constraints n (gs++hs)=constraints n gs++constraints (n+gs.length) hs := by
  induction gs generalizing n with
  | nil => simp [constraints]
  | cons g gs ih =>
    simp [constraints,ih,List.append_assoc,Nat.add_assoc,Nat.add_comm 1 gs.length]

theorem run_append (n : Nat) (a : Nat→Bool) (gs hs : List Gate) :
    run n a (gs++hs)=run (n+gs.length) (run n a gs) hs := by
  induction gs generalizing n a with
  | nil => simp [run]
  | cons g gs ih =>
    simp [run,ih,Nat.add_assoc,Nat.add_comm 1 gs.length]

theorem extension_conservative {n : Nat} {f : Formula} {gs : List Gate}
    (bd : Bounded n f) (wf : WellFormed n gs) :
    Satisfiable (f++constraints n gs) ↔ Satisfiable f := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,((PvsNP.CircuitCNF.model_append a f _).mp h).1⟩
  · rintro ⟨a,h⟩
    refine ⟨run n a gs,(PvsNP.CircuitCNF.model_append _ _ _).mpr ⟨?_,PvsNP.CircuitCNF.run_models _ _ _ wf⟩⟩
    exact (model_agree bd (fun i hi => PvsNP.CircuitCNF.run_before n a gs i hi)).mpr h

theorem constraints_width (n : Nat) (gs : List Gate) :
    ∀ c∈constraints n gs,c.length≤3 := by
  intro c hc
  exact PvsNP.CircuitCNF.circuit_width n gs 0 c (List.mem_append_left _ hc)

structure Certificate where
  records : List GateRecord
  steps : List ResolutionProof.Step
  deriving DecidableEq, Repr

def Certificate.gates (p : Certificate) : List Gate := p.records.map GateRecord.gate

def Certificate.extended (n : Nat) (f : Formula) (p : Certificate) : Formula :=
  f++constraints n p.gates

/-- A fixed original ambient width is chosen before any extension.
The mask checker has exact ordinary resolution semantics. -/
def verify (f : Formula) (p : Certificate) : Bool :=
  let n := (formulaCode f).length
  recordsValid n p.records &&
    ResolutionProof.Mask.verify (n+p.records.length) (p.extended n f) p.steps

theorem verify_exact {f : Formula} {p : Certificate} :
    verify f p=true ↔
      recordsValid (formulaCode f).length p.records=true ∧
      ResolutionProof.verify (p.extended (formulaCode f).length f) p.steps=true := by
  unfold verify
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h,r⟩
    have wf := records_well_formed h
    have bd : Bounded ((formulaCode f).length) f := fun c hc l hl => lit_lt_formula hc hl
    have fit : Bounded ((formulaCode f).length+p.records.length) (p.extended (formulaCode f).length f) :=
      extension_cnf_bounded bd wf (by simp [Certificate.gates])
    exact ⟨h,(ResolutionProof.Mask.verify_exact _ _ _ fit).symm ▸ r⟩
  · rintro ⟨h,r⟩
    have wf := records_well_formed h
    have bd : Bounded ((formulaCode f).length) f := fun c hc l hl => lit_lt_formula hc hl
    have fit : Bounded ((formulaCode f).length+p.records.length) (p.extended (formulaCode f).length f) :=
      extension_cnf_bounded bd wf (by simp [Certificate.gates])
    exact ⟨h,(ResolutionProof.Mask.verify_exact _ _ _ fit) ▸ r⟩

theorem sound {f : Formula} {p : Certificate} (h : verify f p=true) : ¬Satisfiable f := by
  obtain ⟨valid,checked⟩ := verify_exact.mp h
  have bd : Bounded ((formulaCode f).length) f := fun c hc l hl => lit_lt_formula hc hl
  exact fun sat => ResolutionProof.sound checked ((extension_conservative bd (records_well_formed valid)).mpr sat)

theorem complete {f : Formula} (h : ¬Satisfiable f) : ∃ p,verify f p=true := by
  obtain ⟨ss,ok⟩ := ResolutionProof.complete h
  exact ⟨⟨[],ss⟩,verify_exact.mpr ⟨rfl,by simpa [Certificate.extended,Certificate.gates,constraints] using ok⟩⟩

theorem exists_iff_unsat (f : Formula) : (∃ p,verify f p=true) ↔ ¬Satisfiable f :=
  ⟨fun ⟨_,h⟩ => sound h,complete⟩

end PvsNP.CNF.ExtendedResolution
