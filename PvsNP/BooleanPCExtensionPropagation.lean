import PvsNP.BooleanPCUnitSubstitution

/-! Gate equations and derived input bit equations imply the
correct output bit equation, at the same degree cap (at least two).
The proof applies to every truth table, including repeated inputs. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed run write gateFormula)
open ParityProjection (value)

theorem derive_gate_value {m out d : Nat} {g : Gate} {inputs : List Poly}
    (valid : g.valid out) (on : out<m) (a : Nat→Bool)
    (gate : Derivable m (d+1) inputs (gateEquation m out g))
    (known : ∀ i<out,Derivable m (d+1) inputs (bitEquation m i (a i))) :
    Derivable m (d+1) inputs (bitEquation m out (g.eval a)) := by
  cases g with
  | constant b =>
    apply Derivable.equiv gate (cap_mono (bit_equation_cap m out _) (by omega))
    intro w wl
    rw [gate_equation_eval wl valid on,bit_equation_eval wl on]
    rfl
  | unary i f =>
    have iv : i<out := valid
    have hi : i<m := Nat.lt_trans valid on
    have row := gate.substitute_bit hi (a i) (known i valid)
    apply Derivable.equiv row (cap_mono (bit_equation_cap m out _) (by omega))
    intro w wl
    rw [restricted_eval (degreeOK_fits gate.cap) wl hi,
      gate_equation_eval (List.length_set.trans wl) valid on,
      bit_equation_eval wl on]
    change Bool.xor (value (w.set i (a i)) out) (f (value (w.set i (a i)) i)) =
      Bool.xor (value w out) (f (a i))
    rw [set_other (by omega : i≠out),set_value (by omega : i<w.length)]
  | binary i j f =>
    have iv : i<out := valid.1
    have jv : j<out := valid.2
    have hi : i<m := Nat.lt_trans valid.1 on
    have hj : j<m := Nat.lt_trans valid.2 on
    have row := gate.substitute_bit hi (a i) (known i valid.1)
    have row' := row.substitute_bit hj (a j) (known j valid.2)
    apply Derivable.equiv row' (cap_mono (bit_equation_cap m out _) (by omega))
    intro w wl
    have il : i<w.length := by omega
    have jl : j<w.length := by omega
    have il' : i<(w.set j (a j)).length := by simpa using il
    rw [restricted_eval (degreeOK_fits row.cap) wl hj,
      restricted_eval (degreeOK_fits gate.cap) (List.length_set.trans wl) hi,
      gate_equation_eval (List.length_set.trans (List.length_set.trans wl)) valid on,
      bit_equation_eval wl on]
    change Bool.xor (value ((w.set j (a j)).set i (a i)) out)
      (f (value ((w.set j (a j)).set i (a i)) i) (value ((w.set j (a j)).set i (a i)) j)) =
      Bool.xor (value w out) (f (a i) (a j))
    rw [set_other (by omega : i≠out),set_other (by omega : j≠out),set_value il']
    by_cases same : i=j
    · subst j
      rw [set_value il']
    · rw [set_other same,set_value jl]

theorem derive_run_values {m start d : Nat} {gs : List Gate} {inputs : List Poly}
    (wf : WellFormed start gs) (bound : start+gs.length≤m)
    (a : Nat→Bool)
    (gates : ∀ p∈gateEquations m start gs,Derivable m (d+1) inputs p)
    (known : ∀ i<start,Derivable m (d+1) inputs (bitEquation m i (a i))) :
    ∀ i<start+gs.length,Derivable m (d+1) inputs (bitEquation m i (run start a gs i)) := by
  induction gs generalizing start a with
  | nil => simpa [run] using known
  | cons g gs ih =>
    have on : start<m := by simp at bound; omega
    have tail : start+1+gs.length≤m := by simp at bound; omega
    let b := write a start (g.eval a)
    have gate := derive_gate_value wf.1 on a (gates _ (by simp [gateEquations])) known
    have kb : ∀ i<start+1,Derivable m (d+1) inputs (bitEquation m i (b i)) := by
      intro i hi
      by_cases same : i=start
      · subst i
        simpa [b,write] using gate
      · simpa [b,write,same] using known i (by omega)
    intro i hi
    apply ih wf.2 tail b (fun p hp => gates p (by simp [gateEquations,hp])) kb
    simp at hi
    omega

theorem bit_equation_input {m d i : Nat} {b : Bool} {inputs : List Poly} 
    (hi : i<m) (d1 : 1≤d) (mem : reduce (clauseFalse m [⟨i,b⟩])∈inputs) :
    Derivable m d inputs (bitEquation m i b) := by
  have expr : Equivalent m (reduce (clauseFalse m [⟨i,b⟩])) (bitEquation m i b) := by
    intro w wl
    rw [odd_reduce,bit_equation_eval wl hi]
    have h := eval_clause_false w [⟨i,b⟩] (by intro l hl; simp at hl; subst l; exact (show i<w.length by omega))
    have h' : eval w (clauseFalse m [⟨i,b⟩])=DecisionDiagram.Branching.CoverTable.Signed.indicator (!(clauseSat w [⟨i,b⟩])) := by
      simpa only [wl] using h
    rw [h']
    simp only [clauseSat,List.any_cons,List.any_nil,Bool.or_false,lit_value]
    cases value w i <;> cases b <;> rfl
  have cap := degree_of_equiv (fits_clause_false m [⟨i,b⟩])
    (degreeOK_fits (bit_equation_cap m i b))
    (fun w wl => (odd_reduce w _).symm.trans (expr w wl)) (bit_equation_cap m i b)
  exact .equiv (.input mem (cap_mono cap d1)) (cap_mono (bit_equation_cap m i b) d1) expr

theorem bit_equations_conflict {m d i : Nat} {inputs : List Poly}
    (hi : i<m) (left : Derivable m d inputs (bitEquation m i false))
    (right : Derivable m d inputs (bitEquation m i true)) :
    Derivable m d inputs (constant m 1) := by
  apply Derivable.equiv (.add left right) (degree_constant m d)
  intro a al
  rw [odd_reduce,eval_append,odd_add,bit_equation_eval al hi,bit_equation_eval al hi,const_eval_odd al]
  cases value a i <;> rfl

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
