import PvsNP.BooleanPCExtensionGate

/-! Fresh, ordered gate equations are conservative extensions.
Every model of the original formula can be lifted, preserving
all original coordinates; every extended model projects back. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed Model run gateFormula constraints)
open ParityProjection (value)

def gateEquations (m start : Nat) : List Gate → List Poly
  | [] => []
  | g::gs => gateEquation m start g::gateEquations m (start+1) gs

def ZeroModel (a : Bits) (ps : List Poly) : Prop :=
  ∀ p∈ps,odd (eval a p)=false

theorem zero_model_append (a : Bits) (ps qs : List Poly) :
    ZeroModel a (ps++qs) ↔ ZeroModel a ps ∧ ZeroModel a qs := by
  simp [ZeroModel,List.mem_append]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h,k⟩ p hp
    exact hp.elim (h p) (k p)

theorem gate_model_iff {m start : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=m) (wf : WellFormed start gs) (bound : start+gs.length≤m) :
    ZeroModel a (gateEquations m start gs) ↔ Model (value a) (constraints start gs) := by
  induction gs generalizing start with
  | nil => simp [gateEquations,ZeroModel,constraints,PvsNP.CircuitCNF.Model]
  | cons g gs ih =>
    have on : start<m := by simp at bound; omega
    have tail : start+1+gs.length≤m := by simp at bound; omega
    change ZeroModel a ([gateEquation m start g]++gateEquations m (start+1) gs) ↔
      Model (value a) (gateFormula start g++constraints (start+1) gs)
    rw [zero_model_append,PvsNP.CircuitCNF.model_append,ih wf.2 tail,
      PvsNP.CircuitCNF.gate_correct]
    have e : ZeroModel a [gateEquation m start g] ↔
        value a start=g.eval (value a) := by
      simp only [ZeroModel,List.mem_singleton,forall_eq]
      exact gate_equation_zero_iff al wf.1 on
    rw [e]

theorem polynomial_inputs_model {m : Nat} {f : Formula} {a : Bits}
    (al : a.length=m) (bd : BooleanPolynomial.Bounded m f) :
    ZeroModel a (polynomialInputs m f) ↔ Model (value a) f := by
  constructor
  · intro h c hc
    have z := h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    rw [odd_reduce] at z
    have ce : eval a (clauseFalse m c)=
        DecisionDiagram.Branching.CoverTable.Signed.indicator (!(clauseSat a c)) := by
      have e := eval_clause_false a c (fun l hl => by rw [al]; exact bd c hc l hl)
      simpa only [al] using e
    rw [ce] at z
    have s : clauseSat a c=true := by cases e : clauseSat a c <;> simp [e,DecisionDiagram.Branching.CoverTable.Signed.indicator,odd_one,odd_zero] at z ⊢
    exact (ResolutionProof.clause_sat_holds a c).mp s
  · intro h p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    rw [odd_reduce]
    have ce : eval a (clauseFalse m c)=
        DecisionDiagram.Branching.CoverTable.Signed.indicator (!(clauseSat a c)) := by
      have e := eval_clause_false a c (fun l hl => by rw [al]; exact bd c hc l hl)
      simpa only [al] using e
    have s := (ResolutionProof.clause_sat_holds a c).mpr (h c hc)
    rw [ce,s]
    rfl

def extensionInputs (m start : Nat) (f : Formula) (gs : List Gate) : List Poly :=
  polynomialInputs m f++gateEquations m start gs

theorem extension_model_iff {m start : Nat} {f : Formula} {gs : List Gate} {a : Bits}
    (al : a.length=m) (bd : BooleanPolynomial.Bounded m f)
    (wf : WellFormed start gs) (bound : start+gs.length≤m) :
    ZeroModel a (extensionInputs m start f gs) ↔ Model (value a) (f++constraints start gs) := by
  rw [extensionInputs,zero_model_append,polynomial_inputs_model al bd,
    gate_model_iff al wf bound,PvsNP.CircuitCNF.model_append]

theorem model_agree {n : Nat} {f : Formula} {a b : Nat→Bool}
    (bd : BooleanPolynomial.Bounded n f) (eq : ∀ i<n,a i=b i) :
    Model a f ↔ Model b f := by
  constructor <;> intro h c hc
  · obtain ⟨l,hl,yes⟩ := h c hc
    exact ⟨l,hl,(eq l.index (bd c hc l hl)).symm.trans yes⟩
  · obtain ⟨l,hl,yes⟩ := h c hc
    exact ⟨l,hl,(eq l.index (bd c hc l hl)).trans yes⟩

def assignmentBits (m : Nat) (a : Nat→Bool) : Bits :=
  List.ofFn (fun i : Fin m => a i.val)

theorem assignment_bits_length (m : Nat) (a : Nat→Bool) : (assignmentBits m a).length=m := by
  simp [assignmentBits]

theorem assignment_bits_value {m i : Nat} (a : Nat→Bool) (hi : i<m) :
    value (assignmentBits m a) i=a i := by
  simp [value,assignmentBits,hi]

theorem gate_formula_bounded {m out : Nat} {g : Gate}
    (valid : g.valid out) (on : out<m) : BooleanPolynomial.Bounded m (gateFormula out g) := by
  cases g with
  | constant b =>
    intro c hc l hl
    simp [gateFormula] at hc
    subst c
    simp at hl
    subst l
    exact on
  | unary i f =>
    have il : i<m := Nat.lt_trans valid on
    intro c hc l hl
    simp [gateFormula] at hc
    rcases hc with rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> assumption
  | binary i j f =>
    have il : i<m := Nat.lt_trans valid.1 on
    have jl : j<m := Nat.lt_trans valid.2 on
    intro c hc l hl
    simp [gateFormula] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> simp at hl <;>
      rcases hl with rfl|rfl|rfl <;> assumption

theorem constraints_bounded {m start : Nat} {gs : List Gate}
    (wf : WellFormed start gs) (bound : start+gs.length≤m) :
    BooleanPolynomial.Bounded m (constraints start gs) := by
  induction gs generalizing start with
  | nil => simp [constraints,BooleanPolynomial.Bounded]
  | cons g gs ih =>
    have on : start<m := by simp at bound; omega
    have tail : start+1+gs.length≤m := by simp at bound; omega
    intro c hc l hl
    rcases List.mem_append.mp hc with hg|ht
    · exact gate_formula_bounded wf.1 on c hg l hl
    · exact ih wf.2 tail c ht l hl

theorem extension_lift {start m : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded start f) (wf : WellFormed start gs)
    (bound : start+gs.length≤m) (a : Nat→Bool) (model : Model a f) :
    ∃ w : Bits,w.length=m ∧ (∀ i<start,value w i=a i) ∧
      ZeroModel w (extensionInputs m start f gs) := by
  let b := run start a gs
  let w := assignmentBits m b
  have al : w.length=m := assignment_bits_length _ _
  have eq : ∀ i<start,value w i=a i := by
    intro i hi
    rw [assignment_bits_value b (by omega)]
    exact PvsNP.CircuitCNF.run_before _ _ _ _ hi
  have fm : BooleanPolynomial.Bounded m f :=
    fun c hc l hl => Nat.lt_of_lt_of_le (bd c hc l hl) (by omega)
  have gm := constraints_bounded wf bound
  have runmodel := PvsNP.CircuitCNF.run_models start a gs wf
  have gate : Model (value w) (constraints start gs) :=
    (model_agree gm (fun i hi => assignment_bits_value b hi)).mpr runmodel
  have orig : Model (value w) f := (model_agree bd eq).mpr model
  exact ⟨w,al,eq,(extension_model_iff al fm wf bound).mpr
    ((PvsNP.CircuitCNF.model_append _ _ _).mpr ⟨orig,gate⟩)⟩

theorem extension_projection {m start : Nat} {f : Formula} {gs : List Gate} {w : Bits}
    (al : w.length=m) (bd : BooleanPolynomial.Bounded start f)
    (wf : WellFormed start gs) (bound : start+gs.length≤m)
    (h : ZeroModel w (extensionInputs m start f gs)) : Model (value w) f := by
  have fm : BooleanPolynomial.Bounded m f :=
    fun c hc l hl => Nat.lt_of_lt_of_le (bd c hc l hl) (by omega)
  exact ((PvsNP.CircuitCNF.model_append _ _ _).mp ((extension_model_iff al fm wf bound).mp h)).1

theorem extension_sat_iff {m start : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded start f) (wf : WellFormed start gs)
    (bound : start+gs.length≤m) :
    Satisfiable f ↔ ∃ w : Bits,w.length=m ∧ ZeroModel w (extensionInputs m start f gs) := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨w,al,_,z⟩ := extension_lift bd wf bound a h
    exact ⟨w,al,z⟩
  · rintro ⟨w,al,z⟩
    exact ⟨value w,extension_projection al bd wf bound z⟩

theorem extension_unique_coordinates {m start : Nat} {f : Formula} {gs : List Gate} {a b : Bits}
    (al : a.length=m) (bl : b.length=m)
    (bd : BooleanPolynomial.Bounded m f) (wf : WellFormed start gs)
    (bound : start+gs.length≤m)
    (ha : ZeroModel a (extensionInputs m start f gs)) (hb : ZeroModel b (extensionInputs m start f gs))
    (eq : ∀ i<start,value a i=value b i) :
    ∀ i<start+gs.length,value a i=value b i := by
  have ma := ((PvsNP.CircuitCNF.model_append _ _ _).mp ((extension_model_iff al bd wf bound).mp ha)).2
  have mb := ((PvsNP.CircuitCNF.model_append _ _ _).mp ((extension_model_iff bl bd wf bound).mp hb)).2
  intro i hi
  have h := PvsNP.CircuitCNF.run_agree start (value a) (value b) gs wf eq i hi
  rw [PvsNP.CircuitCNF.model_run _ _ _ ma,PvsNP.CircuitCNF.model_run _ _ _ mb] at h
  exact h

theorem gate_equations_cap (m start : Nat) (gs : List Gate) :
    ∀ p∈gateEquations m start gs,degreeOK m 2 p=true := by
  induction gs generalizing start with
  | nil => simp [gateEquations]
  | cons g gs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact gate_equation_cap _ _ _
    · exact ih (start+1) p hp

theorem gate_equations_size (m start : Nat) (gs : List Gate) :
    sparseSize (gateEquations m start gs)≤5*gs.length := by
  induction gs generalizing start with
  | nil => simp [sparseSize,gateEquations]
  | cons g gs ih =>
    have head := gate_equation_length m start g
    have tail := ih (start+1)
    simp only [gateEquations,sparseSize,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    omega

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
