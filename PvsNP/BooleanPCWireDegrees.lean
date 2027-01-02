import PvsNP.BooleanPCExtensionElimination

/-! A constructive degree profile for actual ordered gate networks.
The bound is propagated through the finite truth-table ANF:
affine gates take the maximum of their input bounds and nonlinear
binary gates may add the bounds. This is a degree bound, not a
claim that the expanded representations are small. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open PvsNP.CircuitCNF (Gate WellFormed constraints Model)
open ParityProjection (value)

def quadraticBit (f : Bool→Bool→Bool) : Bool :=
  Bool.xor (Bool.xor (f false false) (f true false))
    (Bool.xor (f false true) (f true true))

def gateWirePoly (n : Nat) (w : Nat→Poly) : Gate→Poly
  | .constant b => selectPoly b (constant n 1)
  | .unary i f =>
    reduce (selectPoly (f false) (constant n 1)++
      selectPoly (Bool.xor (f false) (f true)) (w i))
  | .binary i j f =>
    reduce (selectPoly (f false false) (constant n 1)++
      selectPoly (Bool.xor (f false false) (f true false)) (w i)++
      selectPoly (Bool.xor (f false false) (f false true)) (w j)++
      selectPoly (quadraticBit f) (mul (w i) (w j)))

def gateWireDegree (b : Nat→Nat) : Gate→Nat
  | .constant _ => 0
  | .unary i _ => b i
  | .binary i j f => if quadraticBit f then b i+b j else max (b i) (b j)

theorem gate_wire_cap {n : Nat} {w : Nat→Poly} {b : Nat→Nat}
    (cap : ∀ i,degreeOK n (b i) (w i)=true) (g : Gate) :
    degreeOK n (gateWireDegree b g) (gateWirePoly n w g)=true := by
  cases g with
  | constant v => exact select_cap (degree_constant _ _) _
  | unary i f =>
    exact cap_reduce (cap_append (select_cap (degree_constant _ _) _) (select_cap (cap i) _))
  | binary i j f =>
    let D := gateWireDegree b (.binary i j f)
    have hi : b i≤D := by
      change b i≤(if quadraticBit f then b i+b j else max (b i) (b j))
      split <;> omega
    have hj : b j≤D := by
      change b j≤(if quadraticBit f then b i+b j else max (b i) (b j))
      split <;> omega
    have last : degreeOK n D (selectPoly (quadraticBit f) (mul (w i) (w j)))=true := by
      cases h : quadraticBit f
      · rfl
      · have eq : D=b i+b j := by simp [D,gateWireDegree,h]
        rw [eq]
        exact mul_cap (cap i) (cap j)
    exact cap_reduce (cap_append (cap_append (cap_append
      (select_cap (degree_constant n D) _) (select_cap (cap_mono (cap i) hi) _))
      (select_cap (cap_mono (cap j) hj) _)) last)

theorem gate_wire_eval {n : Nat} {w : Nat→Poly} {b : Nat→Nat} {a : Bits}
    (cap : ∀ i,degreeOK n (b i) (w i)=true) (al : a.length=n) (g : Gate) :
    odd (eval a (gateWirePoly n w g))=g.eval (fun i => odd (eval a (w i))) := by
  cases g with
  | constant v => rw [gateWirePoly,select_eval,const_eval_odd al]; cases v <;> rfl
  | unary i f =>
    rw [gateWirePoly,odd_reduce,eval_append,odd_add,select_eval,select_eval,const_eval_odd al]
    simp only [Bool.and_true]
    exact bool_xor_gate_unary f _
  | binary i j f =>
    simp only [gateWirePoly,odd_reduce,eval_append,odd_add,select_eval]
    rw [const_eval_odd al,eval_mul (al ▸ degreeOK_fits (cap i)) (al ▸ degreeOK_fits (cap j)),odd_mul]
    simp only [Bool.and_true]
    exact bool_xor_gate_binary f _ _

def replaceWire {α : Type} (w : Nat→α) (i : Nat) (v : α) : Nat→α :=
  fun j => if j=i then v else w j

def wireNetwork (n start : Nat) (w : Nat→Poly) : List Gate→Nat→Poly
  | [] => w
  | g::gs => wireNetwork n (start+1) (replaceWire w start (gateWirePoly n w g)) gs

def degreeNetwork (start : Nat) (b : Nat→Nat) : List Gate→Nat→Nat
  | [] => b
  | g::gs => degreeNetwork (start+1) (replaceWire b start (gateWireDegree b g)) gs

theorem wire_network_cap {n start : Nat} {w : Nat→Poly} {b : Nat→Nat}
    (cap : ∀ i,degreeOK n (b i) (w i)=true) (gs : List Gate) (i : Nat) :
    degreeOK n (degreeNetwork start b gs i) (wireNetwork n start w gs i)=true := by
  induction gs generalizing start w b with
  | nil => exact cap i
  | cons g gs ih =>
    apply ih
    intro j
    by_cases eq : j=start
    · simpa [replaceWire,eq] using gate_wire_cap cap g
    · simpa [replaceWire,eq] using cap j

theorem wire_network_eval {n start : Nat} {w : Nat→Poly} {b : Nat→Nat} {a : Bits}
    (cap : ∀ i,degreeOK n (b i) (w i)=true) (al : a.length=n)
    (gs : List Gate) :
    (fun i => odd (eval a (wireNetwork n start w gs i)))=
      PvsNP.CircuitCNF.run start (fun i => odd (eval a (w i))) gs := by
  induction gs generalizing start w b with
  | nil => rfl
  | cons g gs ih =>
    let w' := replaceWire w start (gateWirePoly n w g)
    let b' := replaceWire b start (gateWireDegree b g)
    have cap' : ∀ i,degreeOK n (b' i) (w' i)=true := by
      intro i
      by_cases eq : i=start
      · simpa [w',b',replaceWire,eq] using gate_wire_cap cap g
      · simpa [w',b',replaceWire,eq] using cap i
    have eq : (fun i => odd (eval a (w' i)))=
      PvsNP.CircuitCNF.write (fun i => odd (eval a (w i))) start
        (g.eval (fun i => odd (eval a (w i)))) := by
      funext i
      by_cases e : i=start
      · simpa [w',replaceWire,PvsNP.CircuitCNF.write,e] using gate_wire_eval cap al g
      · simp [w',replaceWire,PvsNP.CircuitCNF.write,e]
    change (fun i => odd (eval a (wireNetwork n (start+1) w' gs i)))=_
    rw [ih cap',eq]
    rfl

theorem wire_network_outside (n start : Nat) (w : Nat→Poly) (gs : List Gate)
    (i : Nat) (outside : i<start ∨ start+gs.length≤i) :
    wireNetwork n start w gs i=w i := by
  induction gs generalizing start w with
  | nil => rfl
  | cons g gs ih =>
    have no : i≠start := by
      simp only [List.length_cons] at outside
      omega
    have outside' : i<start+1 ∨ start+1+gs.length≤i := by
      simp only [List.length_cons] at outside
      omega
    change wireNetwork n (start+1) (replaceWire w start (gateWirePoly n w g)) gs i=_
    rw [ih _ _ outside']
    simp [replaceWire,no]

def networkPolys (n : Nat) (gs : List Gate) : Nat→Poly :=
  wireNetwork n n (varPoly n) gs

def networkDegrees (n : Nat) (gs : List Gate) : Nat→Nat :=
  degreeNetwork n (fun _ => 1) gs

theorem network_polys_cap (n : Nat) (gs : List Gate) (i : Nat) :
    degreeOK n (networkDegrees n gs i) (networkPolys n gs i)=true :=
  wire_network_cap (var_cap n) gs i

theorem network_polys_identity {n : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) {i : Nat} (hi : i<n) :
    odd (eval a (networkPolys n gs i))=value a i := by
  have eq := congrFun (wire_network_eval (var_cap n) al gs (start := n)) i
  rw [PvsNP.CircuitCNF.run_before _ _ _ _ hi,var_eval_odd al hi] at eq
  exact eq

theorem network_polys_model {n m : Nat} {gs : List Gate} {a : Bits}
    (al : a.length=n) (wf : WellFormed n gs) (nm : n+gs.length≤m) :
    Model (value (wireBits (networkPolys n gs) a 0 m)) (constraints n gs) := by
  have eq := wire_network_eval (var_cap n) al gs (start := n)
  have mod := PvsNP.CircuitCNF.run_models n (fun i => odd (eval a (varPoly n i))) gs wf
  intro c hc
  obtain ⟨l,hl,yes⟩ := mod c hc
  have lt := constraints_bounded wf nm c hc l hl
  refine ⟨l,hl,?_⟩
  rw [wire_bits_value _ _ _ _ _ lt,Nat.zero_add]
  exact (congrFun eq l.index).trans yes

/-- The explicit profile suffices for the restricted elimination
theorem; this is independent of whether a smaller representation
could exist. -/
theorem network_extension_elimination {m n k d : Nat} {f : Formula} {gs : List Gate}
    (wf : WellFormed n gs) (nm : n+gs.length≤m) (bd : BooleanPolynomial.Bounded n f)
    (scope : ∀ c∈f,(InterfaceTable.clauseScope c).length≤k*(d+1))
    (profile : ∀ i,networkDegrees n gs i≤k)
    (h : Derivable m d (extensionInputs m n f gs) (constant m 1)) :
    Derivable n (k*(d+1)) (polynomialInputs n f) (constant n 1) :=
  restricted_extension_elimination wf nm bd scope
    (fun i => cap_mono (network_polys_cap n gs i) (profile i))
    (fun _ al _ hi => network_polys_identity al hi)
    (fun _ al => network_polys_model al wf nm) h

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
