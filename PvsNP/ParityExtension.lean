import PvsNP.ParityProjection
import PvsNP.CircuitCNF

/-! A small extended CNF for parity, using the existing verified
constant and binary truth-table gate encoding. Eliminating the
auxiliary variables while preserving the exact input relation
requires exponentially many ordinary CNF clauses. -/
set_option autoImplicit false
namespace PvsNP.CNF.ParityProjection
open Residual (satisfies)
open CircuitCNF (Gate gateFormula gate_correct model_append)
open VariableElimination (override)

def chain (base : Nat) : List Nat → Formula
  | [] => [[⟨base,false⟩]]
  | i::is => chain base is ++
      gateFormula (base+is.length+1) (.binary i (base+is.length) Bool.xor)

def chainOutput (base : Nat) (is : List Nat) : Nat := base+is.length

theorem chain_eval (base : Nat) (is : List Nat) (a : Nat → Bool)
    (h : satisfies a (chain base is)) :
    a (chainOutput base is)=parity (is.map a) := by
  induction is with
  | nil => simpa [chain,chainOutput,satisfies,parity] using h
  | cons i is ih =>
    obtain ⟨before,gate⟩ := (model_append a _ _).mp h
    have eq := (gate_correct a (base+is.length+1) (.binary i (base+is.length) Bool.xor)).mp gate
    change a (base+is.length+1)=Bool.xor (a i) (a (base+is.length)) at eq
    simp only [chainOutput,List.length_cons,List.map_cons,parity]
    rw [← Nat.add_assoc,eq]
    exact congrArg (Bool.xor (a i)) (ih before)

theorem chain_support (base : Nat) (is : List Nat)
    (valid : ∀ i∈is, i<base) (c : Clause) (hc : c∈chain base is)
    (l : Literal) (hl : l∈c) : l.index≤chainOutput base is := by
  induction is with
  | nil =>
    simp [chain] at hc
    subst c
    simp at hl
    subst l
    simp [chainOutput]
  | cons i is ih =>
    simp only [chain,List.mem_append] at hc
    rcases hc with h | h
    · have old := ih (fun j hj => valid j (by simp [hj])) h
      simp [chainOutput] at old ⊢
      omega
    · have lt := valid i (by simp)
      simp [gateFormula] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp at hl <;>
        rcases hl with rfl | rfl | rfl <;> simp [chainOutput] <;> omega

theorem keep_model {a b : Nat → Bool} {f : Formula}
    (eq : ∀ c ∈ f, ∀ l ∈ c, a l.index=b l.index)
    (h : satisfies a f) : satisfies b f := by
  intro c hc
  obtain ⟨l,hl,yes⟩ := h c hc
  exact ⟨l,hl,(eq c hc l hl).symm.trans yes⟩

theorem chain_witness (base : Nat) (is : List Nat)
    (valid : ∀ i ∈ is, i<base) (a : Nat → Bool) :
    ∃ b : Nat → Bool, (∀ i<base, b i=a i) ∧ satisfies b (chain base is) := by
  induction is with
  | nil =>
    refine ⟨override a base false,?_,?_⟩
    · intro i hi
      simp [override,show i≠base by omega]
    · simp [chain,satisfies,override]
  | cons i is ih =>
    have vtail : ∀ j∈is, j<base := fun j hj => valid j (by simp [hj])
    obtain ⟨b,eq,model⟩ := ih vtail
    let out := base+is.length+1
    let v := override b out (Bool.xor (b i) (b (base+is.length)))
    have same (j : Nat) (hj : j<out) : v j=b j := by
      simp [v,override,show j≠out by omega]
    refine ⟨v,fun j hj => (same j (by dsimp [out]; omega)).trans (eq j hj),?_⟩
    apply (model_append _ _ _).mpr
    refine ⟨keep_model (fun c hc l hl => ?_) model,?_⟩
    · have h := chain_support base is vtail c hc l hl
      exact (same l.index (by simp [chainOutput] at h; dsimp [out]; omega)).symm
    · apply (gate_correct v out (.binary i (base+is.length) Bool.xor)).mpr
      have lt := valid i (by simp)
      change v out=Bool.xor (v i) (v (base+is.length))
      rw [same i (by dsimp [out]; omega),same (base+is.length) (by dsimp [out]; omega)]
      simp [v,override]

theorem chain_count (base : Nat) (is : List Nat) :
    (chain base is).length=4*is.length+1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [chain,gateFormula,ih]; omega

def extended (n : Nat) : Formula :=
  chain n (List.range n) ++ [[⟨n+n,false⟩]]

theorem extended_count (n : Nat) : (extended n).length=4*n+2 := by
  simp [extended,chain_count]

theorem values_range (w : Bits) (n : Nat) (len : w.length=n) :
    (List.range n).map (value w)=w := by
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  simp [value,List.getElem?_eq_getElem hj]

/-- Existential extension over the auxiliary wire indices captures
exactly the even input words. -/
theorem extended_projects (n : Nat) (w : Bits) (len : w.length=n) :
    (∃ a : Nat → Bool, (∀ i<n, a i=value w i) ∧ satisfies a (extended n))
      ↔ parity w=false := by
  have valid : ∀ i∈List.range n, i<n := fun i h => List.mem_range.mp h
  constructor
  · rintro ⟨a,agree,h⟩
    obtain ⟨chainModel,output⟩ := (model_append a _ _).mp h
    have eq := chain_eval n (List.range n) a chainModel
    have off : a (n+n)=false := by simpa [CircuitCNF.Model] using output
    have mapEq : (List.range n).map a=(List.range n).map (value w) :=
      List.map_congr_left (fun i hi => agree i (valid i hi))
    rw [mapEq,values_range w n len] at eq
    simpa [chainOutput,off] using eq.symm
  · intro even
    obtain ⟨a,agree,model⟩ := chain_witness n (List.range n) valid (value w)
    refine ⟨a,agree,(model_append a _ _).mpr ⟨model,?_⟩⟩
    have eq := chain_eval n (List.range n) a model
    have mapEq : (List.range n).map a=(List.range n).map (value w) :=
      List.map_congr_left (fun i hi => agree i (valid i hi))
    rw [mapEq,values_range w n len,even] at eq
    simpa [CircuitCNF.Model,chainOutput] using eq

/-- Any ordinary CNF representing the exact projected relation must
be exponential in the number of original inputs. This does not
rule out a compact alternate representation or a fast SAT test. -/
theorem projection_blowup (k : Nat) (f : Formula)
    (rep : ∀ w : Bits, w.length=k+1 →
      (satisfies (value w) f ↔
        ∃ a : Nat → Bool, (∀ i<k+1, a i=value w i) ∧ satisfies a (extended (k+1)))) :
    (extended (k+1)).length=4*(k+1)+2 ∧ 2^k≤f.length := by
  refine ⟨extended_count _,parity_clause_lower k f ?_⟩
  intro w len
  exact (rep w len).trans (extended_projects _ w len)


theorem extended_support (n : Nat) (c : Clause) (hc : c∈extended n)
    (l : Literal) (hl : l∈c) : l.index≤2*n := by
  rcases List.mem_append.mp hc with h | h
  · have bound := chain_support n (List.range n) (fun i hi => List.mem_range.mp hi) c h l hl
    simp [chainOutput] at bound
    omega
  · simp at h
    subst c
    simp at hl
    subst l
    simp
    omega

def auxiliary (n : Nat) : List Nat := List.range' n (n+1)

def projected (n : Nat) : Formula :=
  VariableElimination.eliminateMany (auxiliary n) (extended n)

theorem auxiliary_mem (n i : Nat) : i∈auxiliary n ↔ n≤i ∧ i≤2*n := by
  rw [auxiliary,List.mem_range'_1]
  omega

theorem projected_correct (n : Nat) : RepresentsEven n (projected n) := by
  intro w len
  rw [projected,VariableElimination.eliminateMany_correct]
  constructor
  · rintro ⟨a,agree,model⟩
    apply (extended_projects n w len).mp
    refine ⟨a,?_,model⟩
    intro i hi
    have out : i∉auxiliary n := by rw [auxiliary_mem]; omega
    exact (agree i out).symm
  · intro even
    obtain ⟨a,agree,model⟩ := (extended_projects n w len).mpr even
    let b : Nat → Bool := fun i => if i∈auxiliary n then a i else value w i
    refine ⟨b,fun i hi => by simp [b,hi],keep_model (fun c hc l hl => ?_) model⟩
    have le := extended_support n c hc l hl
    by_cases h : l.index∈auxiliary n
    · simp [b,h]
    · have lt : l.index<n := by rw [auxiliary_mem] at h; omega
      simp [b,h,agree _ lt]

theorem projected_size (k : Nat) : 2^k≤(projected (k+1)).length :=
  parity_clause_lower k _ (projected_correct (k+1))

/-- Explicit existential variable elimination on the small extended
formula has exponential output even though its projected relation
has a very short XOR circuit. -/
theorem elimination_exponential (k : Nat) :
    (extended (k+1)).length=4*(k+1)+2 ∧
      2^k≤(projected (k+1)).length :=
  ⟨extended_count _,projected_size k⟩

#guard (extended 3).length == 14
#guard (projected 3).length ≥ 4


theorem chain_width (base : Nat) (is : List Nat) (c : Clause) (hc : c∈chain base is) :
    c.length≤3 := by
  induction is with
  | nil => simp [chain] at hc; subst c; simp
  | cons i is ih =>
    rcases List.mem_append.mp hc with h | h
    · exact ih h
    · exact CircuitCNF.gate_width _ _ _ h

theorem extended_width (n : Nat) (c : Clause) (hc : c∈extended n) : c.length≤3 := by
  rcases List.mem_append.mp hc with h | h
  · exact chain_width _ _ _ h
  · simp at h
    subst c
    simp

theorem width_literal_bound (f : Formula) (k : Nat) (h : ∀ c∈f, c.length≤k) :
    literalCount f≤k*f.length := by
  induction f with
  | nil => simp [literalCount]
  | cons c f ih =>
    have top := h c (by simp)
    have tail := ih (fun d hd => h d (by simp [hd]))
    simp only [literalCount,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ] at *
    omega

/-- The input extension is polynomial in its concrete unary-return
encoding as well as linear in the number of clauses. -/
theorem extended_bit_bound (n : Nat) :
    (formulaCode (extended n)).length≤(4*n+4)*(3*(4*n+2))+(4*n+2) := by
  have support (l : Literal) (h : l∈(extended n).flatten) : l.index≤2*n := by
    obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp h
    exact extended_support n c hc l hl
  have bits := CNF.formula_length_le (extended n) (2*n) support
  have lits := width_literal_bound (extended n) 3 (extended_width n)
  rw [extended_count] at bits lits
  have le : (2*(2*n)+4)*literalCount (extended n)≤(2*(2*n)+4)*(3*(4*n+2)) :=
    Nat.mul_le_mul_left _ lits
  have eq : 2*(2*n)+4=4*n+4 := by omega
  rw [eq] at bits le
  omega

end PvsNP.CNF.ParityProjection
