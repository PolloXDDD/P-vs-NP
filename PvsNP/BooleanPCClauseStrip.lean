import PvsNP.BooleanPCStripLocal

/-! Proof-producing strip relation for regular resolution parents.
The full and stripped clauses may use independent named chains.
The induction accounts for every occurrence of the pivot, including
repetition, without ever expanding the full clause polynomial. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open VariableElimination (strip has)

def stripRelation (m A u v : Nat) (seen : Bool) : Poly :=
  if seen then gateEquation m u (joinGate A v) else wireEquality m u v

theorem strip_tail_transport {m x A u v : Nat} {inputs : List Poly} {c : Clause}
    (sign seen : Bool)
    (hx : x<m) (hA : A<m) (bu : clauseWire u c<m) (bv : clauseWire v (strip x c)<m)
    (bd : ∀ l∈c,l.index<m)
    (regular : ∀ l∈c,l.index=x → l.positive=sign)
    (factor : Derivable m 3 inputs (gateEquation m A (literalGate ⟨x,sign⟩)))
    (lu : TailDerived m inputs u c) (lv : TailDerived m inputs v (strip x c))
    (prior : Derivable m 3 inputs (stripRelation m A u v seen)) :
    Derivable m 3 inputs (stripRelation m A (clauseWire u c) (clauseWire v (strip x c))
      (seen || has x sign c)) := by
  induction c generalizing u v seen with
  | nil => simpa [strip,has,clauseWire] using prior
  | cons l ls ih =>
    have ul : u+2<m := by simp [clauseWire] at bu; omega
    have vm : v<m := by unfold clauseWire at bv; omega
    have tailbd : ∀ l∈ls,l.index<m := fun l hl => bd l (by simp [hl])
    have tailreg : ∀ l∈ls,l.index=x → l.positive=sign :=
      fun l hl => regular l (by simp [hl])
    by_cases same : l.index=x
    · have pol : l.positive=sign := regular l (by simp) same
      have lit : l=⟨x,sign⟩ := by cases l; simp_all
      have dropped : strip x (l::ls)=strip x ls := by simp [strip,same]
      have seenNow : has x sign (l::ls)=true := by simp [has,same,pol]
      have lp := lu.literal
      rw [lit] at lp
      have eq := literal_wire_equality (by omega : u+1<m) hA hx (by decide : 1≤3) lp factor
      have next : Derivable m 3 inputs (stripRelation m A (u+2) v true) := by
        cases seen
        · exact introduce_factor_wire (by omega : u<m) vm (by omega : u+1<m) hA ul prior lu.join eq
        · exact repeat_factor_wire (by omega : u<m) vm (by omega : u+1<m) hA ul prior lu.join eq
      rw [clause_wire_cons u l ls,dropped,seenNow,Bool.or_true]
      rw [clause_wire_cons u l ls] at bu
      rw [dropped] at bv lv
      have h := ih true bu bv tailbd tailreg lu.tail lv next
      simpa using h
    · have kept : strip x (l::ls)=l::strip x ls := by simp [strip,same]
      have unchanged : has x sign (l::ls)=has x sign ls := by simp [has,same]
      rw [kept] at bv lv
      have vl : v+2<m := by simp [clauseWire] at bv; omega
      have eq := literal_wire_equality (by omega : u+1<m) (by omega : v+1<m)
        (bd l (by simp)) (by decide : 1≤3) lu.literal lv.literal
      have next : Derivable m 3 inputs (stripRelation m A (u+2) (v+2) seen) := by
        cases seen
        · exact equal_wire_step (by omega : u<m) (by omega : v<m) (by omega : u+1<m)
            (by omega : v+1<m) ul vl prior lu.join lv.join eq
        · exact multiplicative_wire_step hA (by omega : u<m) (by omega : v<m)
            (by omega : u+1<m) (by omega : v+1<m) ul vl prior lu.join lv.join eq
      rw [clause_wire_cons u l ls,kept,clause_wire_cons v l (strip x ls),unchanged]
      rw [clause_wire_cons u l ls] at bu
      rw [clause_wire_cons v l (strip x ls)] at bv
      exact ih seen bu bv tailbd tailreg lu.tail lv.tail next

theorem regular_of_absent {x : Nat} {c : Clause} {sign : Bool}
    (h : has x (!sign) c=false) :
    ∀ l∈c,l.index=x → l.positive=sign := by
  intro l hl eq
  by_cases pol : l.positive=sign
  · exact pol
  · have opp : l.positive= !sign := by cases sign <;> cases e : l.positive <;> simp_all
    have e : has x (!sign) c=true := (VariableElimination.has_exact _ _ _).mpr ⟨l,hl,eq,opp⟩
    rw [h] at e
    contradiction

theorem strip_clause_product {m x A u v : Nat} {inputs : List Poly} {c : Clause}
    (sign : Bool) (hx : x<m) (hA : A<m)
    (bu : clauseWire u c<m) (bv : clauseWire v (strip x c)<m)
    (bd : ∀ l∈c,l.index<m)
    (occ : has x sign c=true) (absent : has x (!sign) c=false)
    (factor : Derivable m 3 inputs (gateEquation m A (literalGate ⟨x,sign⟩)))
    (lu : ClauseDerived m inputs u c) (lv : ClauseDerived m inputs v (strip x c)) :
    Derivable m 3 inputs (gateEquation m (clauseWire u c) (joinGate A (clauseWire v (strip x c)))) := by
  have um : u<m := by unfold clauseWire at bu; omega
  have vm : v<m := by unfold clauseWire at bv; omega
  have a := constant_gate_bit um (by decide : 1≤3) lu.initial
  have b := constant_gate_bit vm (by decide : 1≤3) lv.initial
  have prior := equal_bits_same_value um vm (by decide) a b
  have h := strip_tail_transport sign false hx hA bu bv bd (regular_of_absent absent) factor
    lu.tail lv.tail prior
  simpa [stripRelation,occ] using h

theorem strip_clause_parent {m x A u v : Nat} {inputs : List Poly} {c : Clause}
    (sign : Bool) (hx : x<m) (hA : A<m)
    (bu : clauseWire u c<m) (bv : clauseWire v (strip x c)<m)
    (bd : ∀ l∈c,l.index<m)
    (occ : has x sign c=true) (absent : has x (!sign) c=false)
    (factor : Derivable m 3 inputs (gateEquation m A (literalGate ⟨x,sign⟩)))
    (lu : ClauseDerived m inputs u c) (lv : ClauseDerived m inputs v (strip x c)) :
    Derivable m 3 inputs (gateEquation m (clauseWire u c)
      (.binary x (clauseWire v (strip x c)) (fun b a => !(b==sign) && a))) := by
  exact inline_pivot_factor sign hx bv bu hA factor
    (strip_clause_product sign hx hA bu bv bd occ absent factor lu lv)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
