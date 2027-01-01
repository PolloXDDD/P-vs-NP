import PvsNP.ResolutionAccumulatorRewrite

/-! Transport a local normalization rewrite inside arbitrarily long
common prefixes and suffixes. All prefix, local, and suffix gate
clauses are already covered in the same ambient database. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

theorem chain_end_append (start : Nat) (xs ys : Chain) :
    chainEnd start (xs++ys)=chainEnd (chainEnd start xs) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,z⟩
    exact ih z

theorem chain_rows_append {db : Formula} {op : Bool→Bool→Bool} {start : Nat} {xs ys : Chain} :
    ChainRows db op start (xs++ys) ↔
      ChainRows db op start xs ∧ ChainRows db op (chainEnd start xs) ys := by
  induction xs generalizing start with
  | nil => simp [ChainRows,chainEnd]
  | cons p xs ih =>
    rcases p with ⟨a,z⟩
    simp only [List.cons_append,ChainRows,chainEnd,ih]
    exact and_assoc.symm

theorem named_chain_append (u : Nat) (xs ys : List Nat) :
    namedChain u (xs++ys)=namedChain u xs++namedChain (u+xs.length) ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,namedChain,ih,List.length_cons]
    have e : u+1+as.length=u+(as.length+1) := by omega
    rw [e]

/-- Replacing a local section only requires equality of its incoming
accumulators, obtained from the full prefix proof. This lemma
charges both stages and retains every actual earlier premise. -/
theorem prefix_then_rewrite {db : Formula} {op : Bool→Bool→Bool} {u v L a b : Nat}
    {preLeft preRight : Chain}
    (left : ChainRows db op u preLeft) (right : ChainRows db op v preRight)
    (init : WireEq db u v) (pairs : ChainFactorsEq db preLeft preRight)
    (rewrite : ∀ next : Formula, (∀ c∈db,c∈next) →
      WireEq next (chainEnd u preLeft) (chainEnd v preRight) →
      ∃ ss out,run next ss=some out ∧ ss.length≤L ∧ WireEq out a b) :
    ∃ ss out,run db ss=some out ∧ ss.length≤binaryRuleCost*preLeft.length+L ∧
      WireEq out a b := by
  obtain ⟨ps,next,ok,len,eq⟩ := chain_congruence left right init pairs
  obtain ⟨qs,out,rest,cost,final⟩ := rewrite next (run_subset ok) eq
  refine ⟨ps++qs,out,?_,?_,final⟩
  · rw [run_append,ok]
    exact rest
  · simp only [List.length_append]
    omega

/-- One adjacent exchange anywhere in a chain. The two prefix
accumulators, exchanged section outputs, and suffixes may all
be separately allocated and share arbitrary factor wires. -/
theorem whole_exchange {db : Formula} {op : Bool→Bool→Bool}
    {u v x y p z q w : Nat} {as bs xs ys : Chain} (law : Exchange op)
    (init : WireEq db u v)
    (preL : ChainRows db op u as) (preR : ChainRows db op v bs)
    (preEq : ChainFactorsEq db as bs)
    (l1 : GateRows db p (.binary (chainEnd u as) x op)) (l2 : GateRows db z (.binary p y op))
    (r1 : GateRows db q (.binary (chainEnd v bs) y op)) (r2 : GateRows db w (.binary q x op))
    (tailL : ChainRows db op z xs) (tailR : ChainRows db op w ys)
    (tailEq : ChainFactorsEq db xs ys) :
    ∃ ss out,run db ss=some out ∧
      ss.length≤binaryRuleCost*as.length+(exchangeCost+binaryRuleCost*xs.length) ∧
      WireEq out (chainEnd z xs) (chainEnd w ys) := by
  apply prefix_then_rewrite preL preR init preEq
  intro next inc eq
  exact exchange_then_tail law eq (l1.extend inc) (l2.extend inc) (r1.extend inc) (r2.extend inc)
    (chain_rows_extend tailL inc) (chain_rows_extend tailR inc) (chain_factors_extend tailEq inc)

theorem whole_cancel {db : Formula} {u v x p z : Nat} {as bs xs ys : Chain}
    (init : WireEq db u v)
    (preL : ChainRows db Bool.xor u as) (preR : ChainRows db Bool.xor v bs)
    (preEq : ChainFactorsEq db as bs)
    (l1 : GateRows db p (xorGate (chainEnd u as) x)) (l2 : GateRows db z (xorGate p x))
    (tailL : ChainRows db Bool.xor z xs) (tailR : ChainRows db Bool.xor (chainEnd v bs) ys)
    (tailEq : ChainFactorsEq db xs ys) :
    ∃ ss out,run db ss=some out ∧
      ss.length≤binaryRuleCost*as.length+(cancelCost+binaryRuleCost*xs.length) ∧
      WireEq out (chainEnd z xs) (chainEnd (chainEnd v bs) ys) := by
  apply prefix_then_rewrite preL preR init preEq
  intro next inc eq
  exact cancel_then_tail eq (l1.extend inc) (l2.extend inc)
    (chain_rows_extend tailL inc) (chain_rows_extend tailR inc) (chain_factors_extend tailEq inc)

theorem whole_duplicate {db : Formula} {u v x p z w : Nat} {as bs xs ys : Chain}
    (init : WireEq db u v)
    (preL : ChainRows db (· && ·) u as) (preR : ChainRows db (· && ·) v bs)
    (preEq : ChainFactorsEq db as bs)
    (l1 : GateRows db p (andGate (chainEnd u as) x)) (l2 : GateRows db z (andGate p x))
    (r1 : GateRows db w (andGate (chainEnd v bs) x))
    (tailL : ChainRows db (· && ·) z xs) (tailR : ChainRows db (· && ·) w ys)
    (tailEq : ChainFactorsEq db xs ys) :
    ∃ ss out,run db ss=some out ∧
      ss.length≤binaryRuleCost*as.length+(duplicateCost+binaryRuleCost*xs.length) ∧
      WireEq out (chainEnd z xs) (chainEnd w ys) := by
  apply prefix_then_rewrite preL preR init preEq
  intro next inc eq
  exact duplicate_then_tail eq (l1.extend inc) (l2.extend inc) (r1.extend inc)
    (chain_rows_extend tailL inc) (chain_rows_extend tailR inc) (chain_factors_extend tailEq inc)

end PvsNP.CNF.ResolutionProof
