import PvsNP.BooleanPCClauseStrip

/-! Local resolution in the actual clause-chain representation.
Parents, stripped parents and resolvent may have independently
allocated clause circuits; their relationships are derived,
not merely inferred from semantic equality. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open VariableElimination (strip resolve has)

theorem join_replace_left {m out i j k : Nat} {inputs : List Poly}
    (ho : out<m) (hi : i<m) (hj : j<m) (hk : k<m)
    (eq : Derivable m 3 inputs (wireEquality m i j))
    (gate : Derivable m 3 inputs (gateEquation m out (joinGate i k))) :
    Derivable m 3 inputs (gateEquation m out (joinGate j k)) := by
  have prod : Derivable m 3 inputs (product m (wireEquality m i j) ⟨k,false⟩) :=
    .multiply eq hk (cap_mono (gate_cap (wire_equality_cap _ _ _) _) (by decide))
  apply Derivable.equiv (.add gate prod) (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro a al
  rw [odd_reduce,eval_append,odd_add,join_eval al ho hi hk,
    eval_product_odd (degreeOK_fits (wire_equality_cap _ _ _)) al hk,
    wire_equality_eval al hi hj,join_eval al ho hj hk]
  change Bool.xor (Bool.xor (value a out) (value a i && value a k))
    (Bool.xor (value a i) (value a j) && !(value a k==false))=_
  cases value a out <;> cases value a i <;> cases value a j <;> cases value a k <;> rfl

theorem concat_independent_product {m u v r : Nat} {inputs : List Poly} {c e : Clause}
    (bu : clauseWire u c<m) (bv : clauseWire v e<m) (br : clauseWire r (c++e)<m)
    (bc : ∀ l∈c,l.index<m) (be : ∀ l∈e,l.index<m)
    (left : ClauseDerived m inputs u c) (right : ClauseDerived m inputs v e)
    (whole : ClauseDerived m inputs r (c++e)) :
    Derivable m 3 inputs (gateEquation m (clauseWire r (c++e))
      (joinGate (clauseWire u c) (clauseWire v e))) := by
  have prefixBound : clauseWire r c<m := by
    simp [clauseWire,List.length_append,Nat.mul_add] at br ⊢
    omega
  have p := concat_suffix_product br bv be whole right
  have e := clause_equal_transport prefixBound bu bc whole.prefix left
  exact join_replace_left br prefixBound bu bv e p

theorem strip_bound {m x : Nat} {c : Clause} (bd : ∀ l∈c,l.index<m) :
    ∀ l∈strip x c,l.index<m :=
  fun l hl => bd l (List.mem_filter.mp hl).1

theorem pos_parent_transport {m x a p : Nat} {inputs : List Poly}
    (hx : x<m) (ha : a<m) (hp : p<m)
    (h : Derivable m 3 inputs (gateEquation m p (.binary x a (fun b c => !(b==true) && c)))) :
    Derivable m 3 inputs (gateEquation m p (posParentGate x a)) := by
  apply Derivable.equiv h (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  rw [gate_equation_eval_bounded (g := .binary x a _) wl ⟨hx,ha⟩ hp,
    gate_equation_eval_bounded (g := posParentGate x a) wl ⟨hx,ha⟩ hp]
  change Bool.xor (value w p) (!(value w x==true) && value w a)=
    Bool.xor (value w p) (!value w x && value w a)
  cases value w x <;> rfl

theorem neg_parent_transport {m x b n : Nat} {inputs : List Poly}
    (hx : x<m) (hb : b<m) (hn : n<m)
    (h : Derivable m 3 inputs (gateEquation m n (.binary x b (fun a c => !(a==false) && c)))) :
    Derivable m 3 inputs (gateEquation m n (negParentGate x b)) := by
  apply Derivable.equiv h (cap_mono (gate_equation_cap _ _ _) (by decide))
  intro w wl
  rw [gate_equation_eval_bounded (g := .binary x b _) wl ⟨hx,hb⟩ hn,
    gate_equation_eval_bounded (g := negParentGate x b) wl ⟨hx,hb⟩ hn]
  change Bool.xor (value w n) (!(value w x==false) && value w b)=
    Bool.xor (value w n) (value w x && value w b)
  cases value w x <;> rfl

/-- All named chains may be independent, so the claim is about
the canonical list-based regular resolution inference. The
parent zero rows must already be derived. -/
theorem resolve_named_clauses {m x pStart nStart aStart bStart rStart L K : Nat}
    {p n : Clause} {inputs : List Poly}
    (valid : ResolutionProof.valid x p n=true)
    (hx : x<m) (hL : L<m) (hK : K<m)
    (hp : clauseWire pStart p<m) (hn : clauseWire nStart n<m)
    (ha : clauseWire aStart (strip x p)<m) (hb : clauseWire bStart (strip x n)<m)
    (hr : clauseWire rStart (resolve x p n)<m)
    (pbd : ∀ l∈p,l.index<m) (nbd : ∀ l∈n,l.index<m)
    (pfactor : Derivable m 3 inputs (gateEquation m L (literalGate ⟨x,true⟩)))
    (nfactor : Derivable m 3 inputs (gateEquation m K (literalGate ⟨x,false⟩)))
    (pc : ClauseDerived m inputs pStart p) (nc : ClauseDerived m inputs nStart n)
    (ac : ClauseDerived m inputs aStart (strip x p)) (bc : ClauseDerived m inputs bStart (strip x n))
    (rc : ClauseDerived m inputs rStart (resolve x p n))
    (pz : Derivable m 3 inputs (bitEquation m (clauseWire pStart p) false))
    (nz : Derivable m 3 inputs (bitEquation m (clauseWire nStart n) false)) :
    Derivable m 3 inputs (bitEquation m (clauseWire rStart (resolve x p n)) false) := by
  -- Gate equations derived by the strip and concat constructions
  -- need not themselves be fresh declarations, so use the bounded
  -- identities rather than assuming a particular allocation order.
  obtain ⟨pt,pf,nt,nf⟩ := (ResolutionProof.valid_iff x p n).mp valid
  have pe := pos_parent_transport hx ha hp
    (strip_clause_parent true hx hL hp ha pbd pt pf pfactor pc ac)
  have ne := neg_parent_transport hx hb hn
    (strip_clause_parent false hx hK hn hb nbd nt nf nfactor nc bc)
  have re : Derivable m 3 inputs (gateEquation m (clauseWire rStart (resolve x p n))
      (joinGate (clauseWire aStart (strip x p)) (clauseWire bStart (strip x n)))) :=
    concat_independent_product ha hb hr (strip_bound pbd) (strip_bound nbd) ac bc rc
  -- This local algebraic calculation uses only boundedness, even
  -- when stripped-chain outputs were allocated after parent wires.
  let pp := gateValuePoly m (posParentGate x (clauseWire aStart (strip x p)))
  let np := gateValuePoly m (negParentGate x (clauseWire bStart (strip x n)))
  have left : Derivable m 3 inputs pp := by
    apply Derivable.equiv (.add pe pz) (cap_mono (gate_value_cap _ _) (by decide))
    intro w wl
    rw [odd_reduce,eval_append,odd_add,gate_equation_eval_bounded (g := posParentGate x _) wl ⟨hx,ha⟩ hp,
      bit_equation_eval wl hp,gate_value_eval wl (show (posParentGate x _).valid m from ⟨hx,ha⟩) (Nat.le_refl m)]
    cases value w (clauseWire pStart p) <;> cases (posParentGate x (clauseWire aStart (strip x p))).eval (value w) <;> rfl
  have right : Derivable m 3 inputs np := by
    apply Derivable.equiv (.add ne nz) (cap_mono (gate_value_cap _ _) (by decide))
    intro w wl
    rw [odd_reduce,eval_append,odd_add,gate_equation_eval_bounded (g := negParentGate x _) wl ⟨hx,hb⟩ hn,
      bit_equation_eval wl hn,gate_value_eval wl (show (negParentGate x _).valid m from ⟨hx,hb⟩) (Nat.le_refl m)]
    cases value w (clauseWire nStart n) <;> cases (negParentGate x (clauseWire bStart (strip x n))).eval (value w) <;> rfl
  have ld : Derivable m 3 inputs (product m pp ⟨clauseWire bStart (strip x n),false⟩) :=
    .multiply left hb (gate_cap (gate_value_cap _ _) _)
  have rd : Derivable m 3 inputs (product m np ⟨clauseWire aStart (strip x p),false⟩) :=
    .multiply right ha (gate_cap (gate_value_cap _ _) _)
  apply Derivable.equiv (.add (.add ld rd) re) (cap_mono (bit_equation_cap _ _ _) (by decide))
  intro w wl
  simp only [odd_reduce,eval_append,odd_add]
  unfold pp np
  rw [eval_product_odd (degreeOK_fits (gate_value_cap _ _)) wl hb,
    eval_product_odd (degreeOK_fits (gate_value_cap _ _)) wl ha,
    gate_value_eval wl (show (posParentGate x _).valid m from ⟨hx,ha⟩) (Nat.le_refl m),
    gate_value_eval wl (show (negParentGate x _).valid m from ⟨hx,hb⟩) (Nat.le_refl m),
    join_eval wl hr ha hb,bit_equation_eval wl hr]
  change Bool.xor (Bool.xor ((!value w x && value w (clauseWire aStart (strip x p))) &&
    !(value w (clauseWire bStart (strip x n))==false))
    ((value w x && value w (clauseWire bStart (strip x n))) && !(value w (clauseWire aStart (strip x p))==false)))
    (Bool.xor (value w (clauseWire rStart (resolve x p n)))
      (value w (clauseWire aStart (strip x p)) && value w (clauseWire bStart (strip x n))))=
      Bool.xor (value w (clauseWire rStart (resolve x p n))) false
  cases value w x <;> cases value w (clauseWire aStart (strip x p)) <;>
    cases value w (clauseWire bStart (strip x n)) <;> cases value w (clauseWire rStart (resolve x p n)) <;> rfl

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
