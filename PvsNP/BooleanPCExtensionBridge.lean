import PvsNP.BooleanPCExtensionModel

/-! The small gate equation is not an extra assumption: it is the
sum over F2 of the truth-table CNF clause-falsity polynomials. Each
assignment violates at most one of a gate's clauses. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed Model gateFormula constraints)
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

theorem Derivable.sound {n d : Nat} {inputs : List Poly} {p : Poly}
    (h : Derivable n d inputs p) {a : Bits} (al : a.length=n)
    (z : ZeroModel a inputs) : odd (eval a p)=false := by
  induction h with
  | zero => rfl
  | input mem _ => exact z _ mem
  | add _ _ ih jh => rw [odd_reduce,eval_append,odd_add,ih,jh]; rfl
  | multiply hp hl _ ih => rw [eval_product_odd (degreeOK_fits hp.cap) al hl,ih]; rfl
  | equiv _ _ eq ih => rw [←eq a al,ih]

theorem extended_refutation_sound {m start d : Nat} {f : Formula} {gs : List Gate}
    (bd : BooleanPolynomial.Bounded start f) (wf : WellFormed start gs)
    (bound : start+gs.length≤m)
    (ref : Derivable m d (extensionInputs m start f gs) (constant m 1)) :
    ¬Satisfiable f := by
  intro sat
  obtain ⟨w,al,z⟩ := (extension_sat_iff bd wf bound).mp sat
  have h := ref.sound al z
  rw [const_eval_odd al] at h
  contradiction

def clauseSum (n : Nat) (f : Formula) : Poly := (polynomialInputs n f).flatten

def parityViolations (a : Bits) : Formula → Bool
  | [] => false
  | c::cs => Bool.xor (!clauseSat a c) (parityViolations a cs)

theorem clause_sum_eval {n : Nat} {f : Formula} {a : Bits}
    (al : a.length=n) (bd : BooleanPolynomial.Bounded n f) :
    odd (eval a (clauseSum n f))=parityViolations a f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    have tail := ih (fun q hq => bd q (by simp [hq]))
    have ce := eval_clause_false a c (fun l hl => by rw [al]; exact bd c (by simp) l hl)
    change odd (eval a (reduce (clauseFalse n c)++clauseSum n cs))=_
    rw [eval_append,odd_add,odd_reduce]
    have ce' : eval a (clauseFalse n c)=indicator (!(clauseSat a c)) := by simpa only [al] using ce
    rw [ce',tail,parityViolations]
    cases clauseSat a c <;> simp [indicator,odd_one,odd_zero]

theorem lit_value (a : Bits) (i : Nat) (b : Bool) :
    litSat a ⟨i,b⟩=(value a i==b) := rfl

theorem gate_parity (a : Bits) (out : Nat) (g : Gate) :
    parityViolations a (gateFormula out g)=Bool.xor (value a out) (g.eval (value a)) := by
  cases g with
  | constant b =>
    simp only [gateFormula,Gate.eval,parityViolations,clauseSat,List.any_cons,List.any_nil,lit_value,Bool.or_false,Bool.xor_false]
    cases value a out <;> cases b <;> rfl
  | unary i f =>
    simp only [gateFormula,Gate.eval,parityViolations,clauseSat,List.any_cons,List.any_nil,lit_value,Bool.or_false,Bool.xor_false]
    cases value a i <;> cases value a out <;> cases f false <;> cases f true <;> rfl
  | binary i j f =>
    simp only [gateFormula,Gate.eval,parityViolations,clauseSat,List.any_cons,List.any_nil,lit_value,Bool.or_false,Bool.xor_false]
    cases value a i <;> cases value a j <;> cases value a out <;>
      cases f false false <;> cases f true false <;> cases f false true <;> cases f true true <;> rfl

theorem gate_equation_clause_sum {m out : Nat} {g : Gate}
    (valid : g.valid out) (on : out<m) :
    Equivalent m (clauseSum m (gateFormula out g)) (gateEquation m out g) := by
  intro a al
  rw [clause_sum_eval al (gate_formula_bounded valid on),gate_parity,
    gate_equation_eval al valid on]

theorem derive_sum {m d : Nat} {inputs ps : List Poly}
    (h : ∀ p∈ps,Derivable m d inputs p) :
    Derivable m d inputs (reduce ps.flatten) := by
  induction ps with
  | nil => exact .zero
  | cons p ps ih =>
    have head := h p (by simp)
    have tail := ih (fun q hq => h q (by simp [hq]))
    have pf := degreeOK_fits head.cap
    have fit : Fits m ps.flatten := by
      intro t ht
      obtain ⟨q,hq,hm⟩ := List.mem_flatten.mp ht
      exact degreeOK_fits (h q (by simp [hq])).cap t hm
    have pc : degreeOK m d ps.flatten=true := by
      apply degreeOK_iff.mpr
      refine ⟨fit,?_⟩
      intro t ht
      obtain ⟨q,hq,hm⟩ := List.mem_flatten.mp ht
      exact (degreeOK_iff.mp (h q (by simp [hq])).cap).2 t hm
    apply Derivable.equiv (.add head tail) (cap_reduce (cap_append head.cap pc))
    intro a al
    change odd (eval a (reduce (p++reduce ps.flatten)))=odd (eval a (reduce (p++ps.flatten)))
    simp only [odd_reduce,eval_append,odd_add]

theorem gate_scope_le_three (out : Nat) (g : Gate) :
    ∀ c∈gateFormula out g,(InterfaceTable.clauseScope c).length≤3 := by
  intro c hc
  have sub := (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset
    (fun x hx => List.mem_eraseDups.mp hx)
  have w := PvsNP.CircuitCNF.gate_width out g c hc
  simp only [List.length_map] at sub
  exact Nat.le_trans sub w

theorem derive_gate_from_cnf {m d out : Nat} {g : Gate} {inputs : List Poly}
    (valid : g.valid out) (on : out<m) (d3 : 3≤d)
    (premises : ∀ p∈polynomialInputs m (gateFormula out g),p∈inputs) :
    Derivable m d inputs (gateEquation m out g) := by
  have cap := polynomial_inputs_cap (gate_formula_bounded valid on) (gate_scope_le_three out g)
  have sum := derive_sum (fun p hp => Derivable.input (premises p hp) (cap_mono (cap p hp) d3))
  have e := gate_equation_clause_sum valid on
  exact .equiv sum (cap_mono (gate_equation_cap m out g) (by omega))
    (fun a al => (odd_reduce a _).trans (e a al))

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
