import PvsNP.BooleanPCSubstitution

/-! Restricted extension elimination. Wire polynomials of bounded
degree induce a genuine derivation in the unextended calculus.
The intermediate multiplication budget includes one additional
source degree, even when the final source product cancels. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints Model)
open ParityProjection (value)

theorem Derivable.substituteWires {m n k d : Nat} {inputs original : List Poly}
    {w : Nat→Poly} {p : Poly}
    (h : Derivable m d inputs p)
    (cap : ∀ i,degreeOK n k (w i)=true)
    (premises : ∀ q∈inputs,degreeOK m d q=true →
      Derivable n (k*(d+1)) original (polySub n w q)) :
    Derivable n (k*(d+1)) original (polySub n w p) := by
  have le : k*d≤k*(d+1) := Nat.mul_le_mul_left k (by omega)
  induction h with
  | zero => exact .zero
  | input mem pc => exact premises _ mem pc
  | add hp hq ip iq =>
    exact .equiv (.add ip iq)
      (cap_mono (poly_sub_cap cap (cap_reduce (cap_append hp.cap hq.cap))) le)
      (poly_sub_add cap (degreeOK_fits hp.cap) (degreeOK_fits hq.cap))
  | multiply hp hl pc ih =>
    rename_i p l
    have pc' := poly_sub_cap cap hp.cap
    have lc := wire_literal_cap cap l
    have unit : ∀ t∈wireLiteral n w l,t.2=1 := fun _ ht => reduce_one ht
    have prod := ih.poly_mul pc' lc unit (by rw [Nat.mul_succ]; omega)
    exact .equiv prod (cap_mono (poly_sub_cap cap pc) le)
      (poly_sub_product cap (degreeOK_fits hp.cap) hl)
  | equiv hp pc eq ih =>
    exact .equiv ih (cap_mono (poly_sub_cap cap pc) le)
      (poly_sub_equiv cap (degreeOK_fits hp.cap) (degreeOK_fits pc) eq)

theorem literal_agree {a b : Bits} {n : Nat} (eq : ∀ i<n,value a i=value b i)
    {l : Literal} (lt : l.index<n) : litSat a l=litSat b l := by
  change (value a l.index==l.positive)=(value b l.index==l.positive)
  rw [eq _ lt]

theorem clause_agree {a b : Bits} {n : Nat} (eq : ∀ i<n,value a i=value b i)
    {c : Clause} (bd : ∀ l∈c,l.index<n) : clauseSat a c=clauseSat b c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change (litSat a l||clauseSat a ls)=(litSat b l||clauseSat b ls)
    rw [literal_agree eq (bd l (by simp)),ih (fun t ht => bd t (by simp [ht]))]

/-- Semantic identity on original coordinates suffices; no
syntactic equality of representations is assumed. -/
theorem original_row_equiv {m n k : Nat} {w : Nat→Poly} {c : Clause}
    (nm : n≤m) (cap : ∀ i,degreeOK n k (w i)=true)
    (identity : ∀ a : Bits,a.length=n→∀ i<n,odd (eval a (w i))=value a i)
    (bd : ∀ l∈c,l.index<n) :
    Equivalent n (reduce (clauseFalse n c)) (polySub n w (reduce (clauseFalse m c))) := by
  intro a al
  let b := wireBits w a 0 m
  have bl : b.length=m := wire_bits_length _ _ _ _
  have agree : ∀ i<n,value a i=value b i := by
    intro i hi
    have bv := wire_bits_value w a 0 m i (by omega)
    change value a i=value (wireBits w a 0 m) i
    rw [bv,Nat.zero_add,identity a al i hi]
  have aeval := eval_clause_false a c (fun l hl => by rw [al]; exact bd l hl)
  rw [al] at aeval
  have beval := eval_clause_false b c (fun l hl => by rw [bl]; exact Nat.lt_of_lt_of_le (bd l hl) nm)
  rw [bl] at beval
  rw [odd_reduce,poly_sub_eval cap al (fits_reduce (fits_clause_false m c)),odd_reduce,aeval]
  change odd _=odd (eval b (clauseFalse m c))
  rw [beval,clause_agree agree bd]

/-- A model of the actual conservative gate definitions lifts every
gate equation to zero, without requiring the original clauses to
hold. This distinction is essential for a proof transformation. -/
theorem substituted_gate_zero {m n k : Nat} {w : Nat→Poly} {gs : List Gate}
    (nm : n+gs.length≤m) (wf : WellFormed n gs)
    (cap : ∀ i,degreeOK n k (w i)=true)
    (model : ∀ a : Bits,a.length=n→Model (value (wireBits w a 0 m)) (constraints n gs))
    {q : Poly} (hq : q∈gateEquations m n gs) :
    Equivalent n [] (polySub n w q) := by
  intro a al
  have cf := gate_equations_cap m n gs q hq
  rw [poly_sub_eval cap al (degreeOK_fits cf)]
  have z := (gate_model_iff (wire_bits_length w a 0 m) wf nm).mpr (model a al)
  exact (z q hq).symm

/-- Extension elimination under an explicit bounded-degree
representation of every wire. This is a degree simulation, not a
uniform proof-size or time bound. -/
theorem restricted_extension_elimination {m n k d : Nat} {w : Nat→Poly}
    {f : Formula} {gs : List Gate}
    (wf : WellFormed n gs) (nm : n+gs.length≤m)
    (bd : BooleanPolynomial.Bounded n f)
    (scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤k*(d+1))
    (cap : ∀ i,degreeOK n k (w i)=true)
    (identity : ∀ a : Bits,a.length=n→∀ i<n,odd (eval a (w i))=value a i)
    (model : ∀ a : Bits,a.length=n→Model (value (wireBits w a 0 m)) (constraints n gs))
    (h : Derivable m d (extensionInputs m n f gs) (constant m 1)) :
    Derivable n (k*(d+1)) (polynomialInputs n f) (constant n 1) := by
  have le : k*d≤k*(d+1) := Nat.mul_le_mul_left k (by omega)
  have sim := h.substituteWires (n := n) (w := w) (k := k) (original := polynomialInputs n f) cap (by
    intro q hq qc
    rcases List.mem_append.mp hq with orig|extra
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp orig
      have mem : reduce (clauseFalse n c)∈polynomialInputs n f := List.mem_map.mpr ⟨c,hc,rfl⟩
      have old := Derivable.input (n := n) (d := k*(d+1)) mem
        (polynomial_inputs_cap bd scope _ mem)
      exact .equiv old (cap_mono (poly_sub_cap cap qc) le)
        (original_row_equiv (by omega) cap identity (bd c hc))
    · exact .equiv .zero (cap_mono (poly_sub_cap cap qc) le)
        (substituted_gate_zero nm wf cap model extra))
  exact .equiv sim (degree_constant _ _) (poly_sub_constant cap)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
