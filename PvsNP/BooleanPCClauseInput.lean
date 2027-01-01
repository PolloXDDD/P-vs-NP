import PvsNP.BooleanPCClausePack

/-! Link a named clause wire to its original admitted input row.
Only bounded-width input clauses are expanded; derived wide
clauses can remain named throughout resolution. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

def wirePolynomial (m out : Nat) (p : Poly) : Poly :=
  reduce (varPoly m out++p)

theorem wire_polynomial_cap {m e out : Nat} {p : Poly} (pc : degreeOK m e p=true) :
    degreeOK m (max 1 e) (wirePolynomial m out p)=true :=
  cap_reduce (cap_append (cap_mono (var_cap _ _) (Nat.le_max_left _ _))
    (cap_mono pc (Nat.le_max_right _ _)))

theorem wire_polynomial_eval {m out : Nat} {p : Poly} {a : Bits}
    (al : a.length=m) (ho : out<m) :
    odd (eval a (wirePolynomial m out p))=Bool.xor (value a out) (odd (eval a p)) := by
  rw [wirePolynomial,odd_reduce,eval_append,odd_add,var_eval_odd al ho]

theorem literal_gate_cap_one (m out : Nat) (l : Literal) :
    degreeOK m 1 (gateEquation m out (literalGate l))=true := by
  apply cap_reduce
  apply cap_append (var_cap _ _)
  change degreeOK m 1
    (selectPoly (!(false==l.positive)) (constant m 1)++
      selectPoly (Bool.xor (!(false==l.positive)) (!(true==l.positive))) (varPoly m l.index))=true
  exact cap_append (select_cap (cap_mono (constant_cap m) (by decide)) _) (select_cap (var_cap _ _) _)

theorem clause_input_step {m e u s o : Nat} {inputs : List Poly} {p : Poly} {l : Literal}
    (pc : degreeOK m e p=true) (unit : ∀ t∈p,t.2=1) (budget : e+1≤3)
    (hu : u<m) (hs : s<m) (ho : o<m) (hl : l.index<m)
    (prior : Derivable m 3 inputs (wirePolynomial m u p))
    (lit : Derivable m 3 inputs (gateEquation m s (literalGate l)))
    (step : Derivable m 3 inputs (gateEquation m o (joinGate u s))) :
    Derivable m 3 inputs (wirePolynomial m o (product m p l)) := by
  let r := product m (wirePolynomial m u p) ⟨s,false⟩
  let q := mul (gateEquation m s (literalGate l)) p
  have rc : degreeOK m 3 r=true := cap_mono (gate_cap (wire_polynomial_cap pc) _) (by omega)
  have rd : Derivable m 3 inputs r := .multiply prior hs rc
  have qd : Derivable m 3 inputs q :=
    lit.poly_mul (literal_gate_cap_one m s l) pc unit (by omega)
  apply Derivable.equiv (.add (.add step rd) qd)
    (cap_mono (wire_polynomial_cap (gate_cap pc l)) (by omega))
  intro a al
  simp only [odd_reduce,eval_append,odd_add]
  unfold r q
  have gf : Fits a.length (gateEquation m s (literalGate l)) := by rw [al]; exact degreeOK_fits (literal_gate_cap_one _ _ _)
  have pf : Fits a.length p := al ▸ degreeOK_fits pc
  rw [join_eval al ho hu hs,
    eval_product_odd (degreeOK_fits (wire_polynomial_cap pc)) al hs,
    wire_polynomial_eval al hu,eval_mul gf pf,odd_mul,literal_gate_eval al hs hl,
    wire_polynomial_eval al ho,eval_product_odd (degreeOK_fits pc) al hl]
  change Bool.xor (Bool.xor (Bool.xor (value a o) (value a u && value a s))
      (Bool.xor (value a u) (odd (eval a p)) && !(value a s==false)))
      (Bool.xor (value a s) (!(value a l.index==l.positive)) && odd (eval a p)) =
      Bool.xor (value a o) (odd (eval a p) && !(value a l.index==l.positive))
  cases value a o <;> cases value a u <;> cases value a s <;>
    cases odd (eval a p) <;> cases (value a l.index==l.positive) <;> rfl

def clauseProduct (m : Nat) (p : Poly) : Clause → Poly
  | [] => p
  | l::ls => clauseProduct m (product m p l) ls

theorem clause_product_cap {m e : Nat} {p : Poly}
    (pc : degreeOK m e p=true) (c : Clause) :
    degreeOK m (e+c.length) (clauseProduct m p c)=true := by
  induction c generalizing e p with
  | nil => simpa [clauseProduct] using pc
  | cons l ls ih =>
    have h := ih (gate_cap pc l)
    have eq : e+1+ls.length=e+(l::ls).length := by simp; omega
    change degreeOK m (e+(l::ls).length) (clauseProduct m (product m p l) ls)=true
    simpa only [eq] using h

theorem clause_product_eval {m e : Nat} {p : Poly} {a : Bits}
    (al : a.length=m) (pc : degreeOK m e p=true)
    (c : Clause) (bd : ∀ l∈c,l.index<m) :
    odd (eval a (clauseProduct m p c))=(odd (eval a p) && !clauseSat a c) := by
  induction c generalizing e p with
  | nil => simp [clauseProduct,clauseSat]
  | cons l ls ih =>
    change odd (eval a (clauseProduct m (product m p l) ls))=_
    rw [ih (gate_cap pc l) (fun l hl => bd l (by simp [hl])),
      eval_product_odd (degreeOK_fits pc) al (bd l (by simp))]
    change ((odd (eval a p) && !litSat a l) && !clauseSat a ls)=
      (odd (eval a p) && !(litSat a l || clauseSat a ls))
    cases odd (eval a p) <;> cases litSat a l <;> cases clauseSat a ls <;> rfl

theorem tail_wire_polynomial {m e u : Nat} {inputs : List Poly} {p : Poly} {c : Clause}
    (pc : degreeOK m e p=true) (unit : ∀ t∈p,t.2=1)
    (budget : e+c.length≤3) (bu : clauseWire u c<m) (bd : ∀ l∈c,l.index<m)
    (chain : TailDerived m inputs u c)
    (prior : Derivable m 3 inputs (wirePolynomial m u p)) :
    Derivable m 3 inputs (wirePolynomial m (clauseWire u c) (clauseProduct m p c)) := by
  induction c generalizing e u p with
  | nil => exact prior
  | cons l ls ih =>
    have ul : u+2<m := by simp [clauseWire] at bu; omega
    have en : e+1≤3 := by simp at budget; omega
    have next := clause_input_step pc unit en (by omega : u<m) (by omega : u+1<m) ul
      (bd l (by simp)) prior chain.literal chain.join
    rw [clause_wire_cons u l ls] at bu ⊢
    change Derivable m 3 inputs (wirePolynomial m (clauseWire (u+2) ls) (clauseProduct m (product m p l) ls))
    exact ih (gate_cap pc l) (fun _ ht => reduce_one ht) (by simp at budget; omega)
      bu (fun l hl => bd l (by simp [hl])) chain.tail next

theorem admitted_clause_wire_relation {m u : Nat} {inputs : List Poly} {c : Clause}
    (width : c.length≤3) (bu : clauseWire u c<m) (bd : ∀ l∈c,l.index<m)
    (chain : ClauseDerived m inputs u c) :
    Derivable m 3 inputs (wirePolynomial m (clauseWire u c) (reduce (clauseFalse m c))) := by
  have um : u<m := by unfold clauseWire at bu; omega
  have start : Derivable m 3 inputs (wirePolynomial m u (constant m 1)) := by
    apply Derivable.equiv chain.initial (cap_mono (wire_polynomial_cap (constant_cap m)) (by decide))
    intro a al
    rw [gate_equation_eval_bounded (g := .constant true) al trivial um,
      wire_polynomial_eval al um,const_eval_odd al]
    rfl
  have h := tail_wire_polynomial (constant_cap m)
    (by intro t ht; simp [constant] at ht; simp [ht])
    (by simpa using width) bu bd chain.tail start
  have e : Equivalent m (clauseProduct m (constant m 1) c) (reduce (clauseFalse m c)) := by
    intro a al
    rw [clause_product_eval al (constant_cap m) c bd,const_eval_odd al,odd_reduce]
    have ce := eval_clause_false a c (fun l hl => by rw [al]; exact bd l hl)
    have ce' : eval a (clauseFalse m c)=DecisionDiagram.Branching.CoverTable.Signed.indicator (!(clauseSat a c)) := by
      simpa only [al] using ce
    rw [ce']
    cases clauseSat a c <;> rfl
  have cap := degree_of_equiv (fits_clause_false m c)
    (degreeOK_fits (clause_product_cap (constant_cap m) c))
    (fun a al => (odd_reduce a _).symm.trans (e a al).symm)
    (clause_product_cap (constant_cap m) c)
  apply Derivable.equiv h (cap_mono (wire_polynomial_cap cap) (by omega))
  intro a al
  rw [wire_polynomial_eval al bu,wire_polynomial_eval al bu,e a al]

theorem admitted_clause_wire_zero {m u : Nat} {inputs : List Poly} {c : Clause}
    (width : c.length≤3) (bu : clauseWire u c<m) (bd : ∀ l∈c,l.index<m)
    (chain : ClauseDerived m inputs u c)
    (input : Derivable m 3 inputs (reduce (clauseFalse m c))) :
    Derivable m 3 inputs (bitEquation m (clauseWire u c) false) := by
  have h := admitted_clause_wire_relation width bu bd chain
  apply Derivable.equiv (.add h input) (cap_mono (bit_equation_cap _ _ _) (by decide))
  intro a al
  rw [odd_reduce,eval_append,odd_add,wire_polynomial_eval al bu,bit_equation_eval al bu]
  cases value a (clauseWire u c) <;> cases odd (eval a (reduce (clauseFalse m c))) <;> rfl

theorem empty_clause_wire_bit {m u : Nat} {inputs : List Poly} (hu : u<m)
    (chain : ClauseDerived m inputs u []) :
    Derivable m 3 inputs (bitEquation m (clauseWire u []) true) :=
  constant_gate_bit hu (by decide) chain.initial

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
