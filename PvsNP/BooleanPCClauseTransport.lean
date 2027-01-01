import PvsNP.BooleanPCWireTransport

/-! Derivation-level transport of named clause conjunctions.
Two copies of a clause chain have provably equal outputs; a
suffix evaluated from an existing prefix accumulator is its
product with the independently initialized suffix output. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate)

def TailDerived (m : Nat) (inputs : List Poly) (acc : Nat) (c : Clause) : Prop :=
  ∀ p∈gateEquations m (acc+1) (clauseTail acc c),Derivable m 3 inputs p

def ClauseDerived (m : Nat) (inputs : List Poly) (start : Nat) (c : Clause) : Prop :=
  ∀ p∈gateEquations m start (clauseGates start c),Derivable m 3 inputs p

theorem TailDerived.literal {m acc : Nat} {inputs : List Poly} {l : Literal} {ls : Clause}
    (h : TailDerived m inputs acc (l::ls)) :
    Derivable m 3 inputs (gateEquation m (acc+1) (literalGate l)) :=
  h _ (by simp [clauseTail,gateEquations])

theorem TailDerived.join {m acc : Nat} {inputs : List Poly} {l : Literal} {ls : Clause}
    (h : TailDerived m inputs acc (l::ls)) :
    Derivable m 3 inputs (gateEquation m (acc+2) (joinGate acc (acc+1))) :=
  h _ (by simp [clauseTail,gateEquations])

theorem TailDerived.tail {m acc : Nat} {inputs : List Poly} {l : Literal} {ls : Clause}
    (h : TailDerived m inputs acc (l::ls)) :
    TailDerived m inputs (acc+2) ls := by
  intro p hp
  exact h p (by simp [clauseTail,gateEquations,hp])

theorem ClauseDerived.initial {m start : Nat} {inputs : List Poly} {c : Clause}
    (h : ClauseDerived m inputs start c) :
    Derivable m 3 inputs (gateEquation m start (.constant true)) :=
  h _ (by simp [clauseGates,gateEquations])

theorem ClauseDerived.tail {m start : Nat} {inputs : List Poly} {c : Clause}
    (h : ClauseDerived m inputs start c) : TailDerived m inputs start c := by
  intro p hp
  exact h p (by simp [clauseGates,gateEquations,hp])

theorem clause_wire_cons (acc : Nat) (l : Literal) (ls : Clause) :
    clauseWire acc (l::ls)=clauseWire (acc+2) ls := by
  simp [clauseWire,Nat.mul_add]
  omega

theorem tail_equal_transport {m u v : Nat} {inputs : List Poly} {c : Clause}
    (bu : clauseWire u c<m) (bv : clauseWire v c<m)
    (bd : ∀ l∈c,l.index<m)
    (lu : TailDerived m inputs u c) (lv : TailDerived m inputs v c)
    (prior : Derivable m 3 inputs (wireEquality m u v)) :
    Derivable m 3 inputs (wireEquality m (clauseWire u c) (clauseWire v c)) := by
  induction c generalizing u v with
  | nil => exact prior
  | cons l ls ih =>
    have ul : u+2<m := by simp [clauseWire] at bu; omega
    have vl : v+2<m := by simp [clauseWire] at bv; omega
    have same := literal_wire_equality (by omega : u+1<m) (by omega : v+1<m)
      (bd l (by simp)) (by decide : 1≤3) lu.literal lv.literal
    have next := equal_wire_step (by omega : u<m) (by omega : v<m)
      (by omega : u+1<m) (by omega : v+1<m) ul vl prior lu.join lv.join same
    rw [clause_wire_cons u l ls] at bu ⊢
    rw [clause_wire_cons v l ls] at bv ⊢
    exact ih bu bv (fun l hl => bd l (by simp [hl])) lu.tail lv.tail next

theorem clause_equal_transport {m u v : Nat} {inputs : List Poly} {c : Clause}
    (bu : clauseWire u c<m) (bv : clauseWire v c<m)
    (bd : ∀ l∈c,l.index<m)
    (lu : ClauseDerived m inputs u c) (lv : ClauseDerived m inputs v c) :
    Derivable m 3 inputs (wireEquality m (clauseWire u c) (clauseWire v c)) := by
  have um : u<m := by unfold clauseWire at bu; omega
  have vm : v<m := by unfold clauseWire at bv; omega
  have a := constant_gate_bit um (by decide : 1≤3) lu.initial
  have b := constant_gate_bit vm (by decide : 1≤3) lv.initial
  exact tail_equal_transport bu bv bd lu.tail lv.tail
    (equal_bits_same_value um vm (by decide) a b)

theorem tail_product_transport {m A u v : Nat} {inputs : List Poly} {c : Clause}
    (hA : A<m) (bu : clauseWire u c<m) (bv : clauseWire v c<m)
    (bd : ∀ l∈c,l.index<m)
    (lu : TailDerived m inputs u c) (lv : TailDerived m inputs v c)
    (prior : Derivable m 3 inputs (gateEquation m u (joinGate A v))) :
    Derivable m 3 inputs (gateEquation m (clauseWire u c) (joinGate A (clauseWire v c))) := by
  induction c generalizing u v with
  | nil => exact prior
  | cons l ls ih =>
    have ul : u+2<m := by simp [clauseWire] at bu; omega
    have vl : v+2<m := by simp [clauseWire] at bv; omega
    have same := literal_wire_equality (by omega : u+1<m) (by omega : v+1<m)
      (bd l (by simp)) (by decide : 1≤3) lu.literal lv.literal
    have next := multiplicative_wire_step hA (by omega : u<m) (by omega : v<m)
      (by omega : u+1<m) (by omega : v+1<m) ul vl prior lu.join lv.join same
    rw [clause_wire_cons u l ls] at bu ⊢
    rw [clause_wire_cons v l ls] at bv ⊢
    exact ih bu bv (fun l hl => bd l (by simp [hl])) lu.tail lv.tail next

theorem tail_from_prefix_product {m u v : Nat} {inputs : List Poly} {c : Clause}
    (bu : clauseWire u c<m) (bv : clauseWire v c<m)
    (bd : ∀ l∈c,l.index<m)
    (lu : TailDerived m inputs u c) (lv : ClauseDerived m inputs v c) :
    Derivable m 3 inputs (gateEquation m (clauseWire u c) (joinGate u (clauseWire v c))) := by
  have um : u<m := by unfold clauseWire at bu; omega
  have vm : v<m := by unfold clauseWire at bv; omega
  have bit := constant_gate_bit vm (by decide : 1≤3) lv.initial
  exact tail_product_transport um bu bv bd lu lv.tail (multiply_by_true_wire um vm bit)

theorem clause_tail_append (acc : Nat) (c e : Clause) :
    clauseTail acc (c++e)=clauseTail acc c++clauseTail (clauseWire acc c) e := by
  induction c generalizing acc with
  | nil => simp [clauseTail,clauseWire]
  | cons l ls ih =>
    simp only [List.cons_append,clauseTail,ih,clause_wire_cons]

theorem clause_wire_append (acc : Nat) (c e : Clause) :
    clauseWire acc (c++e)=clauseWire (clauseWire acc c) e := by
  simp [clauseWire,Nat.mul_add]
  omega

theorem gate_equations_append (m start : Nat) (gs hs : List Gate) :
    gateEquations m start (gs++hs)=gateEquations m start gs++gateEquations m (start+gs.length) hs := by
  induction gs generalizing start with
  | nil => simp [gateEquations]
  | cons g gs ih =>
    simp [gateEquations,ih,Nat.add_assoc,Nat.add_comm 1 gs.length]

theorem ClauseDerived.prefix {m start : Nat} {inputs : List Poly} {c e : Clause}
    (h : ClauseDerived m inputs start (c++e)) : ClauseDerived m inputs start c := by
  intro p hp
  apply h
  have eq : clauseGates start (c++e)=clauseGates start c++clauseTail (clauseWire start c) e := by
    simp [clauseGates,clause_tail_append]
  rw [eq,gate_equations_append]
  exact List.mem_append_left _ hp

theorem ClauseDerived.suffix {m start : Nat} {inputs : List Poly} {c e : Clause}
    (h : ClauseDerived m inputs start (c++e)) : TailDerived m inputs (clauseWire start c) e := by
  intro p hp
  apply h
  have eq : clauseGates start (c++e)=clauseGates start c++clauseTail (clauseWire start c) e := by
    simp [clauseGates,clause_tail_append]
  rw [eq,gate_equations_append]
  apply List.mem_append_right
  have index : start+(clauseGates start c).length=clauseWire start c+1 := by
    rw [clause_gates_length,clauseWire]
    omega
  rwa [index]

theorem concat_suffix_product {m start v : Nat} {inputs : List Poly} {c e : Clause}
    (bound : clauseWire start (c++e)<m) (bv : clauseWire v e<m)
    (bd : ∀ l∈e,l.index<m)
    (whole : ClauseDerived m inputs start (c++e)) (suffix : ClauseDerived m inputs v e) :
    Derivable m 3 inputs (gateEquation m (clauseWire start (c++e))
      (joinGate (clauseWire start c) (clauseWire v e))) := by
  rw [clause_wire_append] at bound ⊢
  exact tail_from_prefix_product bound bv bd whole.suffix suffix

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
