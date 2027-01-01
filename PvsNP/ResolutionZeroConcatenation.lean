import PvsNP.ResolutionPolynomialAllocatedReduction

/-! The addition inference needs only preservation of zero, not a
general associativity comparison between independent circuit outputs.
Two covered zero XOR rows can be concatenated by genuine numbered
resolution derivations with a linear step bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

theorem pin_proof_embed {db ext : Formula} {w K : Nat} {b : Bool}
    (h : PinProof db w b K) (inc : ∀ c∈db,c∈ext) : PinProof ext w b K := by
  obtain ⟨ss,out,ok,len,pin⟩ := h
  obtain ⟨ts,new,_,check,exactLen,sub⟩ := embed_run_exact inc ok
  exact ⟨ts,new,check,by rwa [exactLen],pin.extend sub⟩

theorem pin_proof_weaken {db : Formula} {w K L : Nat} {b : Bool}
    (h : PinProof db w b K) (le : K≤L) : PinProof db w b L := by
  obtain ⟨ss,out,ok,len,pin⟩ := h
  exact ⟨ss,out,ok,Nat.le_trans len le,pin⟩

/-- Transport an earlier numbered unit derivation through a separate
numbered equality derivation in the same initial database. -/
theorem pin_proof_transport {db : Formula} {a z K L : Nat} {b : Bool}
    (p : PinProof db a b K) (e : EqProof db z a L) :
    PinProof db z b (K+L+localSteps 3 2) := by
  obtain ⟨ps,next,ok,len,pin⟩ := p
  obtain ⟨qs,out,check,bound,final⟩ := eq_proof_pin (eq_proof_embed e (run_subset ok)) pin
  refine ⟨ps++qs,out,?_,?_,final⟩
  · rw [run_append,ok]
    exact check
  · rw [List.length_append]
    omega

def concatZeroCost (n : Nat) : Nat :=
  2*(2*localSteps 2 2)+binaryRuleCost*n+2*localSteps 3 2

theorem concat_zero_cost_mono {a b : Nat} (le : a≤b) : concatZeroCost a≤concatZeroCost b := by
  have h := Nat.mul_le_mul_left binaryRuleCost le
  unfold concatZeroCost
  omega

/-- The two original rows may have shared wires or even be the same
row. Only their actual gate clauses and already covered zero units
are used. A fresh combined XOR block first reproduces the left
zero output; that zero is the neutral input to the right suffix. -/
theorem xor_concat_zero {db : Formula} {u v w : Nat} {xs ys : List Nat}
    (left : BlockRows db true u xs) (right : BlockRows db true v ys)
    (joined : BlockRows db true w (xs++ys))
    (lp : WirePin db (blockOutput u xs) false)
    (rp : WirePin db (blockOutput v ys) false) :
    PinProof db (blockOutput w (xs++ys)) false (concatZeroCost (xs.length+ys.length)) := by
  obtain ⟨pre,tail⟩ := named_rows_split joined.2
  have prefixRows : BlockRows db true w xs := ⟨joined.1,pre⟩
  have p := eq_proof_pin (block_congruence_proof prefixRows left) lp
  obtain ⟨ps,next,ok,len,pin⟩ := p
  have inc := run_subset ok
  have suffixRows : BlockRows next true (w+xs.length) ys :=
    ⟨pin,chain_rows_extend tail inc⟩
  obtain ⟨qs,out,check,bound,res⟩ := eq_proof_pin
    (block_congruence_proof suffixRows (block_rows_extend right inc)) (rp.extend inc)
  refine ⟨ps++qs,out,?_,?_,?_⟩
  · rw [run_append,ok]
    exact check
  · rw [List.length_append]
    unfold concatZeroCost
    rw [Nat.mul_add]
    omega
  · simpa only [blockOutput,List.length_append,Nat.add_assoc] using res

end PvsNP.CNF.ResolutionProof
