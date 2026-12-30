import PvsNP.CutCapacity.Residual

/-!
Choose k = floor(log₂ n / 32). The short-token catalog and
the header fit separately within n/k bits. For smaller lengths
use the original prefix verbatim.
-/
set_option autoImplicit false
namespace PvsNP.CutCapacity
open CNF Sparse

theorem current_cost {k : Nat} (hk : 0 < k) (c : Clause) :
    k * (token k c).length ≤ k * (13*k) + 3 * (c.flatMap litCode).length := by
  have pay := Nat.mul_le_mul_left k (token_length hk c)
  rw [Nat.mul_add,Nat.mul_left_comm k 6] at pay
  have low := Nat.mul_div_le (indices c) k
  have size := clause_length c
  rw [clauseCode,List.length_append,List.length_cons,List.length_nil] at size
  unfold indices at *
  omega

theorem catalog_room {n k : Nat} (positive : 0 < k) (small : 32*k ≤ n.log2) :
    k * 2^(26*k+1) ≤ n := by
  have np : n ≠ 0 := by have := Nat.log2_le_self n; omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := k))))
  rw [←Nat.pow_add]
  exact (Nat.le_log2 np).mp (by omega)

theorem extra_room {n k : Nat} (positive : 0 < k) (small : 32*k ≤ n.log2)
    (big : n.log2 ≤ 64*k) :
    k * (2*n.log2 + 5 + 13*k) ≤ n := by
  have np : n ≠ 0 := by have := Nat.log2_le_self n; omega
  have kp := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  calc
    _ ≤ k * (256*k) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2^k * (2^8 * 2^k) := Nat.mul_le_mul kp (Nat.mul_le_mul_left _ kp)
    _ = 2^(k+(8+k)) := by rw [Nat.pow_add,Nat.pow_add 2 8]
    _ ≤ n := (Nat.le_log2 np).mp (by omega)

theorem name_size {n k : Nat} (positive : 0 < k) (small : 32*k ≤ n.log2)
    (big : n.log2 ≤ 64*k) {x : Bits} (hx : x.length ≤ n) :
    k * ((name n k x).length + 1) ≤ 8*n := by
  classical
  have cat := catalog_room positive small
  have extra := extra_room positive small big
  rw [name]
  split
  next h =>
    let s := Classical.choose (decompose h.1 h.2)
    have len : s.text.length ≤ n := by
      rw [←show x = s.text from Classical.choose_spec (decompose h.1 h.2)]
      exact hx
    simp only [Frame.text,List.length_append] at len
    have a := signature_cost positive s.done
    have b := current_cost positive s.current
    change k * ((true :: s.name k).length + 1) ≤ _
    simp only [Frame.name,List.length_cons,List.length_append,field_length]
    simp only [Nat.mul_add] at extra ⊢
    rw [Nat.mul_left_comm k 2] at extra
    omega
  next _ =>
    have := Nat.log2_le_self n
    simp only [List.length_nil,Nat.zero_add,Nat.mul_one]
    omega

/-- Preserve the verifier separately for every certificate. -/
theorem scanner_descriptions (n : Nat) :
    ∃ (d : Nat) (f : Bits → Bits), d*n.log2 ≤ 512*n ∧
      (∀ x : Bits, x.length ≤ n → (f x).length < d) ∧
      ∀ x y : Bits, x.length ≤ n → y.length ≤ n → f x = f y → Fresh x y := by
  by_cases short : n.log2 < 32
  · refine ⟨n+1,id,?_,by intro x hx; exact Nat.lt_succ_of_le hx,?_⟩
    · rw [Nat.succ_mul]
      have := Nat.mul_le_mul_left n (Nat.le_of_lt short)
      have := Nat.log2_le_self n
      omega
    · intro x y _ _ eq w z
      rw [show x = y from eq]
  · let k := n.log2 / 32
    have pos : 0 < k := by unfold k; omega
    have small : 32*k ≤ n.log2 := by unfold k; omega
    have big : n.log2 ≤ 64*k := by unfold k; omega
    refine ⟨8*n/k,name n k,?_,?_,fun _ _ hx hy eq => same_scan pos hx hy eq⟩
    · apply Nat.le_trans (Nat.mul_le_mul_left _ big)
      rw [Nat.mul_left_comm]
      have := Nat.div_mul_le_self (8*n) k
      omega
    · intro x hx
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm]
      exact name_size pos small big hx

/-- A bounded description for every prefix up to n bits, preserving
    the full (unbounded) residual language. -/
theorem descriptions (n : Nat) :
    ∃ (d : Nat) (f : Bits → Bits), d*n.log2 ≤ 512*n ∧
      (∀ x : Bits, x.length ≤ n → (f x).length < d) ∧
      ∀ x y : Bits, x.length ≤ n → y.length ≤ n → f x = f y →
        ∀ z, LanguageOfCNF (x ++ z) ↔ LanguageOfCNF (y ++ z) := by
  obtain ⟨d,f,budget,cost,read⟩ := scanner_descriptions n
  exact ⟨d,f,budget,cost,fun x y hx hy eq => (read x y hx hy eq).language⟩

end PvsNP.CutCapacity
