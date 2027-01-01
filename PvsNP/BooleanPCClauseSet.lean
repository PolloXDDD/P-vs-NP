import PvsNP.BooleanPCClauseTransport

/-! Literal-set invariance of independently named clause-falsity wires.
The equalities below are derived within degree-three polynomial calculus;
semantic equivalence alone is never an inference rule. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

/-- A conjunction output absorbs its own multiplier by Boolean idempotence. -/
theorem join_absorbs_right {m u s v : Nat} {inputs : List Poly}
    (hu : u<m) (hs : s<m) (hv : v<m)
    (g : Derivable m 3 inputs (gateEquation m v (joinGate u s))) :
    Derivable m 3 inputs (gateEquation m v (joinGate v s)) := by
  have p : Derivable m 3 inputs (product m (gateEquation m v (joinGate u s)) ⟨s,false⟩) :=
    .multiply g hs (gate_cap (gate_equation_cap _ _ _) _)
  apply Derivable.equiv (.add g p) (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  rw [join_eval wl hv hu hs,eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl hs,
    join_eval wl hv hu hs,join_eval wl hv hv hs]
  simp only [show litSat w ⟨s,false⟩ = (value w s==false) from rfl]
  cases value w u <;> cases value w s <;> cases value w v <;> rfl

/-- Absorption is invariant under a separately proved wire equality. -/
theorem absorption_rename {m v s t : Nat} {inputs : List Poly}
    (hv : v<m) (hs : s<m) (ht : t<m)
    (a : Derivable m 3 inputs (gateEquation m v (joinGate v s)))
    (eq : Derivable m 3 inputs (wireEquality m s t)) :
    Derivable m 3 inputs (gateEquation m v (joinGate v t)) := by
  have p : Derivable m 3 inputs (product m (wireEquality m s t) ⟨v,false⟩) :=
    .multiply eq hv (cap_mono (gate_cap (wire_equality_cap _ _ _) _) (by decide))
  apply Derivable.equiv (.add a p) (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  rw [join_eval wl hv hv hs,eval_product_odd (degreeOK_fits (wire_equality_cap _ _ _)) wl hv,
    wire_equality_eval wl hs ht,join_eval wl hv hv ht]
  simp only [show litSat w ⟨v,false⟩ = (value w v==false) from rfl]
  cases value w v <;> cases value w s <;> cases value w t <;> rfl

/-- Every subsequent conjunction preserves an absorbed factor. -/
theorem absorption_forward {m u v s t : Nat} {inputs : List Poly}
    (hu : u<m) (hv : v<m) (hs : s<m) (ht : t<m)
    (a : Derivable m 3 inputs (gateEquation m u (joinGate u s)))
    (g : Derivable m 3 inputs (gateEquation m v (joinGate u t))) :
    Derivable m 3 inputs (gateEquation m v (joinGate v s)) := by
  have p : Derivable m 3 inputs (product m (gateEquation m u (joinGate u s)) ⟨t,false⟩) :=
    .multiply a ht (gate_cap (gate_equation_cap _ _ _) _)
  have q : Derivable m 3 inputs (product m (gateEquation m v (joinGate u t)) ⟨s,false⟩) :=
    .multiply g hs (gate_cap (gate_equation_cap _ _ _) _)
  apply Derivable.equiv (.add (.add g p) q) (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  rw [join_eval wl hv hu ht,eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl ht,
    join_eval wl hu hu hs,eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl hs,
    join_eval wl hv hu ht,join_eval wl hv hv hs]
  simp only [show litSat w ⟨t,false⟩ = (value w t==false) from rfl, show litSat w ⟨s,false⟩ = (value w s==false) from rfl]
  cases value w u <;> cases value w v <;> cases value w s <;> cases value w t <;> rfl

/-- If E absorbs two wires, it absorbs their named conjunction. -/
theorem absorption_join {m E v s t : Nat} {inputs : List Poly}
    (he : E<m) (hv : v<m) (hs : s<m) (ht : t<m)
    (a : Derivable m 3 inputs (gateEquation m E (joinGate E v)))
    (b : Derivable m 3 inputs (gateEquation m E (joinGate E s)))
    (g : Derivable m 3 inputs (gateEquation m t (joinGate v s))) :
    Derivable m 3 inputs (gateEquation m E (joinGate E t)) := by
  have p : Derivable m 3 inputs (product m (gateEquation m E (joinGate E v)) ⟨s,false⟩) :=
    .multiply a hs (gate_cap (gate_equation_cap _ _ _) _)
  have q : Derivable m 3 inputs (product m (gateEquation m t (joinGate v s)) ⟨E,false⟩) :=
    .multiply g he (gate_cap (gate_equation_cap _ _ _) _)
  apply Derivable.equiv (.add (.add b p) q) (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  rw [join_eval wl he he hs,eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl hs,
    join_eval wl he he hv,eval_product_odd (degreeOK_fits (gate_equation_cap _ _ _)) wl he,
    join_eval wl ht hv hs,join_eval wl he he ht]
  simp only [show litSat w ⟨s,false⟩ = (value w s==false) from rfl, show litSat w ⟨E,false⟩ = (value w E==false) from rfl]
  cases value w E <;> cases value w v <;> cases value w s <;> cases value w t <;> rfl

/-- Mutual absorption is equality; no multiplication is needed. -/
theorem mutual_absorption {m E C : Nat} {inputs : List Poly}
    (he : E<m) (hc : C<m)
    (a : Derivable m 3 inputs (gateEquation m E (joinGate E C)))
    (b : Derivable m 3 inputs (gateEquation m C (joinGate C E))) :
    Derivable m 3 inputs (wireEquality m E C) := by
  apply Derivable.equiv (.add a b) (cap_mono (wire_equality_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  rw [join_eval wl he he hc,join_eval wl hc hc he,wire_equality_eval wl he hc]
  cases value w E <;> cases value w C <;> rfl

/-- An absorbed factor stays absorbed through an arbitrary tail. -/
theorem tail_preserves_absorption {m acc s : Nat} {inputs : List Poly} {c : Clause}
    (bound : clauseWire acc c<m) (hs : s<m)
    (tail : TailDerived m inputs acc c)
    (a : Derivable m 3 inputs (gateEquation m acc (joinGate acc s))) :
    Derivable m 3 inputs (gateEquation m (clauseWire acc c) (joinGate (clauseWire acc c) s)) := by
  induction c generalizing acc with
  | nil => exact a
  | cons l ls ih =>
    have h : acc+2<m := by simp [clauseWire] at bound; omega
    have next := absorption_forward (by omega : acc<m) h hs (by omega : acc+1<m) a tail.join
    rw [clause_wire_cons] at bound ⊢
    exact ih bound tail.tail next

/-- Every occurrence implies absorption of any independently defined copy
of its literal-falsity wire. Repetitions and opposite signs are allowed. -/
theorem tail_absorbs_literal {m acc s : Nat} {inputs : List Poly} {c : Clause} {l : Literal}
    (bound : clauseWire acc c<m) (hs : s<m) (hl : l.index<m)
    (tail : TailDerived m inputs acc c) (mem : l∈c)
    (lit : Derivable m 3 inputs (gateEquation m s (literalGate l))) :
    Derivable m 3 inputs (gateEquation m (clauseWire acc c) (joinGate (clauseWire acc c) s)) := by
  induction c generalizing acc with
  | nil => simp at mem
  | cons k ks ih =>
    have h : acc+2<m := by simp [clauseWire] at bound; omega
    rw [clause_wire_cons] at bound ⊢
    rcases List.mem_cons.mp mem with eq | rest
    · subst k
      have a := join_absorbs_right (by omega : acc<m) (by omega : acc+1<m) h tail.join
      have e := literal_wire_equality (by omega : acc+1<m) hs hl (by decide : 1≤3) tail.literal lit
      exact tail_preserves_absorption bound hs tail.tail (absorption_rename h (by omega) hs a e)
    · exact ih bound tail.tail rest

/-- Absorb every factor in a second independently allocated chain. -/
theorem tail_absorbs_subset {m E acc : Nat} {inputs : List Poly} {c : Clause}
    (he : E<m) (bound : clauseWire acc c<m)
    (tail : TailDerived m inputs acc c)
    (factors : ∀ l∈c, ∀ s<m, Derivable m 3 inputs (gateEquation m s (literalGate l)) →
      Derivable m 3 inputs (gateEquation m E (joinGate E s)))
    (prior : Derivable m 3 inputs (gateEquation m E (joinGate E acc))) :
    Derivable m 3 inputs (gateEquation m E (joinGate E (clauseWire acc c))) := by
  induction c generalizing acc with
  | nil => exact prior
  | cons l ls ih =>
    have h : acc+2<m := by simp [clauseWire] at bound; omega
    have hs : acc+1<m := by omega
    have next := absorption_join he (by omega : acc<m) hs h prior
      (factors l (by simp) (acc+1) hs tail.literal) tail.join
    rw [clause_wire_cons] at bound ⊢
    exact ih bound tail.tail (fun l hl => factors l (by simp [hl])) next

/-- Literal inclusion yields derivable absorption between clause outputs. -/
theorem clause_absorbs_subset {m e c : Nat} {inputs : List Poly} {a b : Clause}
    (he : clauseWire e a<m) (hc : clauseWire c b<m)
    (bd : ∀ l∈a,l.index<m)
    (left : ClauseDerived m inputs e a) (right : ClauseDerived m inputs c b)
    (sub : ∀ l∈b,l∈a) :
    Derivable m 3 inputs (gateEquation m (clauseWire e a)
      (joinGate (clauseWire e a) (clauseWire c b))) := by
  have cm : c<m := by unfold clauseWire at hc; omega
  have bit := constant_gate_bit cm (by decide : 1≤3) right.initial
  apply tail_absorbs_subset he hc right.tail _ (multiply_by_true_wire he cm bit)
  intro l hl s hs lit
  exact tail_absorbs_literal he hs (bd l (sub l hl)) left.tail (sub l hl) lit

/-- Exact literal-set equivalence, not list equality, suffices to transport
clause outputs at degree three. -/
theorem clause_set_equal_transport {m e c : Nat} {inputs : List Poly} {a b : Clause}
    (he : clauseWire e a<m) (hc : clauseWire c b<m)
    (bd : ∀ l∈a,l.index<m)
    (left : ClauseDerived m inputs e a) (right : ClauseDerived m inputs c b)
    (same : ∀ l,l∈a ↔ l∈b) :
    Derivable m 3 inputs (wireEquality m (clauseWire e a) (clauseWire c b)) :=
  mutual_absorption he hc
    (clause_absorbs_subset he hc bd left right (fun l h => (same l).mpr h))
    (clause_absorbs_subset hc he (fun l h => bd l ((same l).mpr h)) right left
      (fun l h => (same l).mp h))

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
