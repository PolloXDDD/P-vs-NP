import PvsNP.ResolutionFactorPlan

/-! Every elementary normalization step is witnessed by a numbered
resolution derivation between the outputs of actual allocated blocks.
The bound is uniform in the ambient variable indices. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PvsNP.CNF.ResolutionProof
open PvsNP.CircuitCNF (constraints WellFormed)

def BlockRows (db : Formula) (p : Bool) (u : Nat) (xs : List Nat) : Prop :=
  WirePin db u (neutral p) ∧ ChainRows db (factorOp p) u (namedChain u xs)

theorem block_rows {db : Formula} {p : Bool} {u : Nat} {xs : List Nat}
    (inc : ∀ c∈constraints u (factorBlock p u xs),c∈db) :
    BlockRows db p u xs := by
  refine ⟨constant_pin ?_,named_chain_rows ?_⟩
  · intro c hc
    exact ⟨c,inc c (List.mem_append_left _ (List.mem_filter.mp hc).1),fun _ h => h⟩
  · intro c hc
    exact inc c (List.mem_append_right _ hc)

theorem named_rows_split {db : Formula} {op : Bool→Bool→Bool} {u : Nat}
    {xs ys : List Nat} (h : ChainRows db op u (namedChain u (xs++ys))) :
    ChainRows db op u (namedChain u xs) ∧
      ChainRows db op (u+xs.length) (namedChain (u+xs.length) ys) := by
  rw [named_chain_append,chain_rows_append,named_chain_end] at h
  exact h

theorem named_rows_three {db : Formula} {op : Bool→Bool→Bool} {u : Nat}
    {pre mid post : List Nat}
    (h : ChainRows db op u (namedChain u (pre++mid++post))) :
    ChainRows db op u (namedChain u pre) ∧
    ChainRows db op (u+pre.length) (namedChain (u+pre.length) mid) ∧
    ChainRows db op (u+pre.length+mid.length) (namedChain (u+pre.length+mid.length) post) := by
  obtain ⟨left,right⟩ := named_rows_split h
  obtain ⟨first,second⟩ := named_rows_split left
  exact ⟨first,second,by simpa only [List.length_append,Nat.add_assoc] using right⟩

def moveCost (L : Nat) : Nat :=
  binaryRuleCost*L+exchangeCost+cancelCost+duplicateCost

theorem chain_move {db : Formula} {p : Bool} {u v : Nat} {xs ys : List Nat}
    (move : FactorMove p xs ys)
    (left : ChainRows db (factorOp p) u (namedChain u xs))
    (right : ChainRows db (factorOp p) v (namedChain v ys))
    (init : WireEq db u v) :
    EqProof db (blockOutput u xs) (blockOutput v ys) (moveCost xs.length) := by
  cases move with
  | exchange pre post x y =>
    obtain ⟨lp,lm,ls⟩ := named_rows_three left
    obtain ⟨rp,rm,rs⟩ := named_rows_three right
    have law : Exchange (factorOp p) := by cases p <;> first | exact and_exchange | exact xor_exchange
    simp only [namedChain,ChainRows] at lm rm
    have l1 := lm.1
    have l2 := lm.2.1
    have r1 := rm.1
    have r2 := rm.2.1
    simp only [List.length_cons,List.length_nil] at ls rs
    have eu : u+pre.length+1+1=u+pre.length+2 := by omega
    have ev : v+pre.length+1+1=v+pre.length+2 := by omega
    rw [← eu] at ls
    rw [← ev] at rs
    have l1' : GateRows db (u+pre.length+1) (.binary (chainEnd u (namedChain u pre)) x (factorOp p)) := by
      simpa only [named_chain_end] using l1
    have r1' : GateRows db (v+pre.length+1) (.binary (chainEnd v (namedChain v pre)) y (factorOp p)) := by
      simpa only [named_chain_end] using r1
    obtain ⟨ss,out,ok,len,eq⟩ := whole_exchange (as := namedChain u pre) (bs := namedChain v pre)
      (xs := namedChain (u+pre.length+1+1) post) (ys := namedChain (v+pre.length+1+1) post) (p := u+pre.length+1) (q := v+pre.length+1) law init lp rp
      named_factors_same l1' l2 r1' r2 ls rs named_factors_same
    refine ⟨ss,out,ok,?_,?_⟩
    · rw [named_chain_length,named_chain_length] at len
      have b : binaryRuleCost*(pre.length+post.length)≤binaryRuleCost*(pre++[x,y]++post).length :=
        Nat.mul_le_mul_left _ (by simp; omega)
      rw [Nat.mul_add] at b
      unfold moveCost
      omega
    · simp only [named_chain_end,blockOutput,List.length_append,List.length_cons,List.length_nil] at eq ⊢
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using eq
  | cancel pre post x h =>
    subst p
    obtain ⟨lp,lm,ls⟩ := named_rows_three left
    obtain ⟨rp,rs⟩ := named_rows_split right
    simp only [factorOp,namedChain,ChainRows] at lm
    have l1 := lm.1
    have l2 := lm.2.1
    simp only [List.length_cons,List.length_nil] at ls
    have eu : u+pre.length+1+1=u+pre.length+2 := by omega
    rw [← eu] at ls
    have l1' : GateRows db (u+pre.length+1) (xorGate (chainEnd u (namedChain u pre)) x) := by
      simpa [named_chain_end,factorOp,xorGate,andGate] using l1
    have rs' : ChainRows db Bool.xor (chainEnd v (namedChain v pre)) (namedChain (v+pre.length) post) := by
      simpa [named_chain_end,factorOp] using rs
    obtain ⟨ss,out,ok,len,eq⟩ := whole_cancel (as := namedChain u pre) (bs := namedChain v pre)
      (xs := namedChain (u+pre.length+1+1) post) (ys := namedChain (v+pre.length) post) (p := u+pre.length+1) init lp rp named_factors_same l1' l2 ls rs' named_factors_same
    refine ⟨ss,out,ok,?_,?_⟩
    · rw [named_chain_length,named_chain_length] at len
      have b : binaryRuleCost*(pre.length+post.length)≤binaryRuleCost*(pre++[x,x]++post).length :=
        Nat.mul_le_mul_left _ (by simp; omega)
      rw [Nat.mul_add] at b
      unfold moveCost
      omega
    · simp only [named_chain_end,blockOutput,List.length_append,List.length_cons,List.length_nil] at eq ⊢
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using eq
  | duplicate pre post x h =>
    subst p
    obtain ⟨lp,lm,ls⟩ := named_rows_three left
    obtain ⟨rp,rm,rs⟩ := named_rows_three right
    simp only [factorOp,namedChain,ChainRows] at lm rm
    have l1 := lm.1
    have l2 := lm.2.1
    have r1 := rm.1
    simp only [List.length_cons,List.length_nil] at ls rs
    have eu : u+pre.length+1+1=u+pre.length+2 := by omega
    rw [← eu] at ls
    have l1' : GateRows db (u+pre.length+1) (andGate (chainEnd u (namedChain u pre)) x) := by
      simpa [named_chain_end,factorOp,xorGate,andGate] using l1
    have r1' : GateRows db (v+pre.length+1) (andGate (chainEnd v (namedChain v pre)) x) := by
      simpa [named_chain_end,factorOp,andGate] using r1
    obtain ⟨ss,out,ok,len,eq⟩ := whole_duplicate (as := namedChain u pre) (bs := namedChain v pre)
      (xs := namedChain (u+pre.length+1+1) post) (ys := namedChain (v+pre.length+1) post) (p := u+pre.length+1) init lp rp named_factors_same l1' l2 r1' ls rs named_factors_same
    refine ⟨ss,out,ok,?_,?_⟩
    · rw [named_chain_length,named_chain_length] at len
      have b : binaryRuleCost*(pre.length+post.length)≤binaryRuleCost*(pre++[x,x]++post).length :=
        Nat.mul_le_mul_left _ (by simp; omega)
      rw [Nat.mul_add] at b
      unfold moveCost
      omega
    · simp only [named_chain_end,blockOutput,List.length_append,List.length_cons,List.length_nil] at eq ⊢
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.zero_add,Nat.add_zero] using eq

def blockMoveCost (L : Nat) : Nat := 2*localSteps 2 2+moveCost L

theorem block_move_proof {db : Formula} {p : Bool} {u v : Nat} {xs ys : List Nat}
    (move : FactorMove p xs ys) (left : BlockRows db p u xs) (right : BlockRows db p v ys) :
    EqProof db (blockOutput u xs) (blockOutput v ys) (blockMoveCost xs.length) := by
  obtain ⟨ps,next,ok,len,eq⟩ := compose_equal_pins left.1 right.1
  have inc := run_subset ok
  obtain ⟨qs,out,rest,bound,final⟩ := chain_move move
    (chain_rows_extend left.2 inc) (chain_rows_extend right.2 inc) eq
  refine ⟨ps++qs,out,?_,?_,final⟩
  · rw [run_append,ok]
    exact rest
  · rw [List.length_append]
    unfold blockMoveCost
    omega

end PvsNP.CNF.ResolutionProof
