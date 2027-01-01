import PvsNP.ResolutionComposedRules

/-! Linear proof-length transport of equality along arbitrary named
binary accumulators. Each pair records a factor wire and the actual
output of the next gate. No semantic equivalence is a free proof rule. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints)

abbrev Chain := List (Nat × Nat)

def chainEnd (start : Nat) : Chain → Nat
  | [] => start
  | (_,z)::tail => chainEnd z tail

def ChainRows (db : Formula) (op : Bool→Bool→Bool) (start : Nat) : Chain → Prop
  | [] => True
  | (factor,z)::tail => GateRows db z (.binary start factor op) ∧ ChainRows db op z tail

def ChainFactorsEq (db : Formula) : Chain → Chain → Prop
  | [],[] => True
  | (a,_)::xs,(b,_)::ys => WireEq db a b ∧ ChainFactorsEq db xs ys
  | _,_ => False

theorem chain_rows_extend {db out : Formula} {op : Bool→Bool→Bool} {start : Nat} {xs : Chain}
    (h : ChainRows db op start xs) (inc : ∀ c∈db,c∈out) : ChainRows out op start xs := by
  induction xs generalizing start with
  | nil => trivial
  | cons a xs ih =>
    rcases a with ⟨factor,z⟩
    exact ⟨h.1.extend inc,ih h.2⟩

theorem chain_factors_extend {db out : Formula} {xs ys : Chain}
    (h : ChainFactorsEq db xs ys) (inc : ∀ c∈db,c∈out) : ChainFactorsEq out xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons a xs ih =>
    cases ys with
    | nil => exact h
    | cons b ys =>
      rcases a with ⟨a,z⟩
      rcases b with ⟨b,w⟩
      exact ⟨h.1.extend inc,ih h.2⟩

theorem chain_factors_length {db : Formula} {xs ys : Chain} (h : ChainFactorsEq db xs ys) :
    xs.length=ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [ChainFactorsEq]
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons b ys =>
      rcases a with ⟨a,z⟩
      rcases b with ⟨b,w⟩
      simp [ih h.2]

/-- Given an already derived equality of the initial accumulators
and pairwise covered equality of factors, the two final outputs
can be related by at most one local congruence per position. -/
theorem chain_congruence {db : Formula} {op : Bool→Bool→Bool} {u v : Nat} {xs ys : Chain}
    (left : ChainRows db op u xs) (right : ChainRows db op v ys)
    (init : WireEq db u v) (pairs : ChainFactorsEq db xs ys) :
    ∃ ss out,run db ss=some out ∧ ss.length≤binaryRuleCost*xs.length ∧
      WireEq out (chainEnd u xs) (chainEnd v ys) := by
  induction xs generalizing db u v ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],db,rfl,by simp,init⟩
    | cons b ys => exact False.elim pairs
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim pairs
    | cons b ys =>
      rcases a with ⟨a,z⟩
      rcases b with ⟨b,w⟩
      obtain ⟨ps,next,ok,len,nextEq⟩ := compose_binary op left.1 right.1 init pairs.1
      have inc := run_subset ok
      obtain ⟨qs,out,rest,bound,eq⟩ := ih (chain_rows_extend left.2 inc)
        (chain_rows_extend right.2 inc) nextEq (chain_factors_extend pairs.2 inc)
      refine ⟨ps++qs,out,?_,?_,eq⟩
      · rw [run_append,ok]
        exact rest
      · rw [List.length_append,List.length_cons,Nat.mul_succ]
        omega

def ChainPins (db : Formula) (b : Bool) (xs : Chain) : Prop :=
  ∀ p∈xs,WirePin db p.1 b

theorem chain_pins_extend {db out : Formula} {b : Bool} {xs : Chain}
    (h : ChainPins db b xs) (inc : ∀ c∈db,c∈out) : ChainPins out b xs :=
  fun p hp => (h p hp).extend inc

/-- XOR of an arbitrary all-zero chain is zero, as an actual local
resolution proof sequence, with linear step bound. -/
theorem chain_xor_zero {db : Formula} {start : Nat} {xs : Chain}
    (gates : ChainRows db Bool.xor start xs) (init : WirePin db start false)
    (pins : ChainPins db false xs) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 6 3*xs.length ∧
      WirePin out (chainEnd start xs) false := by
  induction xs generalizing db start with
  | nil => exact ⟨[],db,rfl,by simp,init⟩
  | cons p xs ih =>
    rcases p with ⟨factor,z⟩
    obtain ⟨ps,next,ok,len,pin⟩ := compose_xor_zero gates.1 init (pins (factor,z) (by simp))
    have inc := run_subset ok
    have rem : ChainPins db false xs := fun p hp => pins p (by simp [hp])
    obtain ⟨qs,out,rest,bound,res⟩ := ih (chain_rows_extend gates.2 inc) pin (chain_pins_extend rem inc)
    refine ⟨ps++qs,out,?_,?_,res⟩
    · rw [run_append,ok]
      exact rest
    · rw [List.length_append,List.length_cons,Nat.mul_succ]
      omega

/-- Once an AND accumulator is zero, every later accumulator is zero,
without assumptions on the later factors. -/
theorem chain_and_zero {db : Formula} {start : Nat} {xs : Chain}
    (gates : ChainRows db (· && ·) start xs) (init : WirePin db start false) :
    ∃ ss out,run db ss=some out ∧ ss.length≤localSteps 5 3*xs.length ∧
      WirePin out (chainEnd start xs) false := by
  induction xs generalizing db start with
  | nil => exact ⟨[],db,rfl,by simp,init⟩
  | cons p xs ih =>
    rcases p with ⟨factor,z⟩
    obtain ⟨ps,next,ok,len,pin⟩ := compose_and_zero gates.1 init
    obtain ⟨qs,out,rest,bound,res⟩ := ih (chain_rows_extend gates.2 (run_subset ok)) pin
    refine ⟨ps++qs,out,?_,?_,res⟩
    · rw [run_append,ok]
      exact rest
    · rw [List.length_append,List.length_cons,Nat.mul_succ]
      omega

def namedChain (start : Nat) : List Nat → Chain
  | [] => []
  | a::as => (a,start+1)::namedChain (start+1) as

def chainGates (op : Bool→Bool→Bool) (start : Nat) : List Nat → List PvsNP.CircuitCNF.Gate
  | [] => []
  | a::as => .binary start a op::chainGates op (start+1) as

theorem named_chain_length (start : Nat) (xs : List Nat) :
    (namedChain start xs).length=xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons a as ih => simp [namedChain,ih]

theorem chain_gates_length (op : Bool→Bool→Bool) (start : Nat) (xs : List Nat) :
    (chainGates op start xs).length=xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons a as ih => simp [chainGates,ih]

theorem named_chain_end (start : Nat) (xs : List Nat) :
    chainEnd start (namedChain start xs)=start+xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons a as ih => simp [namedChain,chainEnd,ih]; omega

theorem chain_gates_wf {op : Bool→Bool→Bool} {start : Nat} {xs : List Nat}
    (fit : ∀ a∈xs,a<start+1) :
    PvsNP.CircuitCNF.WellFormed (start+1) (chainGates op start xs) := by
  induction xs generalizing start with
  | nil => trivial
  | cons a as ih =>
    refine ⟨⟨by omega,fit a (by simp)⟩,ih ?_⟩
    intro k hk
    have h := fit k (by simp [hk])
    omega

theorem named_chain_rows {db : Formula} {op : Bool→Bool→Bool} {start : Nat} {xs : List Nat}
    (contains : ∀ c∈constraints (start+1) (chainGates op start xs),c∈db) :
    ChainRows db op start (namedChain start xs) := by
  induction xs generalizing start with
  | nil => trivial
  | cons a as ih =>
    refine ⟨?_,ih ?_⟩
    · intro c hc
      exact ⟨c,contains c (List.mem_append_left _ (List.mem_filter.mp hc).1),fun _ h => h⟩
    · intro c hc
      exact contains c (List.mem_append_right _ hc)

theorem named_factors_same {db : Formula} {u v : Nat} {xs : List Nat} :
    ChainFactorsEq db (namedChain u xs) (namedChain v xs) := by
  induction xs generalizing u v with
  | nil => trivial
  | cons a as ih => exact ⟨eq_refl db a,ih⟩

theorem named_chain_congruence {db : Formula} {op : Bool→Bool→Bool} {u v : Nat} {xs : List Nat}
    (left : ∀ c∈constraints (u+1) (chainGates op u xs),c∈db)
    (right : ∀ c∈constraints (v+1) (chainGates op v xs),c∈db)
    (init : WireEq db u v) :
    ∃ ss out,run db ss=some out ∧ ss.length≤binaryRuleCost*xs.length ∧
      WireEq out (u+xs.length) (v+xs.length) := by
  obtain ⟨ss,out,ok,bound,eq⟩ := chain_congruence (named_chain_rows left) (named_chain_rows right)
    init named_factors_same
  exact ⟨ss,out,ok,by simpa [named_chain_length] using bound,by simpa [named_chain_end] using eq⟩

end PvsNP.CNF.ResolutionProof
