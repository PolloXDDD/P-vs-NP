import PvsNP.BooleanPCExtensionBridge

/-! Transfer a derivation with ordered extension equations into the
existing CNF-based normalized calculus. At degree at least three
the gate premises can be replayed using the same cap. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed Model gateFormula constraints)

theorem gate_equations_derive {m d start : Nat} {gs : List Gate} {inputs : List Poly}
    (wf : WellFormed start gs) (bound : start+gs.length≤m) (d3 : 3≤d)
    (premises : ∀ p∈polynomialInputs m (constraints start gs),p∈inputs) :
    ∀ p∈gateEquations m start gs,Derivable m d inputs p := by
  induction gs generalizing start with
  | nil => simp [gateEquations]
  | cons g gs ih =>
    have on : start<m := by simp at bound; omega
    have tail : start+1+gs.length≤m := by simp at bound; omega
    intro p hp
    rcases List.mem_cons.mp hp with rfl|ht
    · apply derive_gate_from_cnf wf.1 on d3
      intro q hq
      apply premises
      simp only [constraints,polynomialInputs,List.map_append,List.mem_append]
      exact Or.inl hq
    · apply ih wf.2 tail
      · intro q hq
        apply premises
        simp only [constraints,polynomialInputs,List.map_append,List.mem_append]
        exact Or.inr hq
      · exact ht

theorem extension_to_cnf {m d start : Nat} {f : Formula} {gs : List Gate} {p : Poly}
    (wf : WellFormed start gs) (bound : start+gs.length≤m) (d3 : 3≤d)
    (h : Derivable m d (extensionInputs m start f gs) p) :
    Derivable m d (polynomialInputs m (f++constraints start gs)) p := by
  apply h.substitute
  intro q hq cap
  rcases List.mem_append.mp hq with input|gate
  · apply Derivable.input _ cap
    simp only [polynomialInputs,List.map_append,List.mem_append]
    exact Or.inl input
  · apply gate_equations_derive wf bound d3 _ q gate
    intro r hr
    simp only [polynomialInputs,List.map_append,List.mem_append]
    exact Or.inr hr

theorem constraints_scope_le_three (start : Nat) (gs : List Gate) :
    ∀ c∈constraints start gs,(InterfaceTable.clauseScope c).length≤3 := by
  induction gs generalizing start with
  | nil => simp [constraints]
  | cons g gs ih =>
    intro c hc
    rcases List.mem_append.mp hc with head|tail
    · exact gate_scope_le_three start g c head
    · exact ih (start+1) c tail

theorem extension_cnf_bounded {m start : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded start f) (wf : WellFormed start gs)
    (bound : start+gs.length≤m) : BooleanPolynomial.Bounded m (f++constraints start gs) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with orig|extra
  · exact Nat.lt_of_lt_of_le (bd c orig l hl) (by omega)
  · exact constraints_bounded wf bound c extra l hl

theorem extension_refutation_detector {m d start : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded start f) (wf : WellFormed start gs)
    (bound : start+gs.length≤m) (d3 : 3≤d)
    (scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤d)
    (h : Derivable m d (extensionInputs m start f gs) (constant m 1)) :
    detect m d (f++constraints start gs)=true := by
  apply derivable_refutation_detect (extension_cnf_bounded bd wf bound) _ (extension_to_cnf wf bound d3 h)
  intro c hc
  exact (List.mem_append.mp hc).elim (scope c)
    (fun extra => Nat.le_trans (constraints_scope_le_three start gs c extra) d3)

theorem extension_refutation_export {m d start : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded start f) (wf : WellFormed start gs)
    (bound : start+gs.length≤m) (d3 : 3≤d)
    (scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤d)
    (h : Derivable m d (extensionInputs m start f gs) (constant m 1)) :
    ∃ ss,exportProof m d (f++constraints start gs)=some ss ∧
      Calculus.verify m d (f++constraints start gs) ss=true := by
  obtain ⟨ss,run⟩ := export_complete (extension_refutation_detector bd wf bound d3 scope h)
  exact ⟨ss,run,export_verified run⟩

theorem extended_full_complete {m start : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded start f) (_wf : WellFormed start gs)
    (bound : start+gs.length≤m) (unsat : ¬Satisfiable f) :
    Derivable m m (extensionInputs m start f gs) (constant m 1) := by
  have fm : BooleanPolynomial.Bounded m f :=
    fun c hc l hl => Nat.lt_of_lt_of_le (bd c hc l hl) (by omega)
  obtain ⟨ss,exported⟩ := (exported_full_iff fm).mpr unsat
  obtain ⟨rows,_,trace⟩ := checked_refuting_trace (export_verified exported)
  have cap := polynomial_inputs_cap fm (fun c hc => scope_bound (fm c hc))
  have h := trace.derive cap
  exact h.substitute (fun q mem pc => .input (List.mem_append_left _ mem) pc)

theorem extended_full_iff {m start : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded start f) (wf : WellFormed start gs)
    (bound : start+gs.length≤m) :
    Derivable m m (extensionInputs m start f gs) (constant m 1) ↔ ¬Satisfiable f :=
  ⟨extended_refutation_sound bd wf bound,extended_full_complete bd wf bound⟩

theorem gate_equations_length (m start : Nat) (gs : List Gate) :
    (gateEquations m start gs).length=gs.length := by
  induction gs generalizing start with
  | nil => rfl
  | cons g gs ih => simp [gateEquations,ih]

theorem gate_equations_bits (m start : Nat) (gs : List Gate) :
    (rowsCode (gateEquations m start gs)).length≤(5*(m+1)+1)*gs.length := by
  rw [rows_code_length (fun p hp => degreeOK_fits (gate_equations_cap m start gs p hp)),
    gate_equations_length,Nat.add_mul (5*(m+1)) 1,Nat.one_mul]
  have h := Nat.mul_le_mul_left (m+1) (gate_equations_size m start gs)
  have e : (m+1)*(5*gs.length)=5*(m+1)*gs.length := by ac_rfl
  rw [e] at h
  exact Nat.add_le_add_right h _

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
