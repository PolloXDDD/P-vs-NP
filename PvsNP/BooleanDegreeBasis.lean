import PvsNP.BooleanRefutation
import PvsNP.AffineDualDecision

/-! Enumerate square-free supports of degree at most d directly.
For fixed d this does not enumerate the entire Boolean cube. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Degree

def weight : Bits → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+weight bs

def basis : Nat → Nat → List Bits
  | 0,_ => [[]]
  | n+1,0 => [List.replicate (n+1) false]
  | n+1,d+1 => (basis n (d+1)).map (false::·) ++ (basis n d).map (true::·)

theorem weight_le (s : Bits) : weight s≤s.length := by
  induction s with
  | nil => simp [weight]
  | cons b bs ih => cases b <;> simp [weight] <;> omega

theorem weight_zero (n : Nat) : weight (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,weight,ih]

theorem weight_zero_iff (s : Bits) :
    weight s=0 ↔ s=List.replicate s.length false := by
  induction s with
  | nil => simp [weight]
  | cons b bs ih =>
    cases b
    · simp [weight,List.replicate_succ,ih]
    · simp [weight,List.replicate_succ]

theorem mem_basis (n d : Nat) (s : Bits) :
    s∈basis n d ↔ s.length=n ∧ weight s≤d := by
  induction n generalizing d s with
  | zero =>
    cases s <;> simp [basis,weight]
  | succ n ih =>
    cases d with
    | zero =>
      constructor
      · intro hm
        have eq : s=List.replicate (n+1) false := by simpa [basis] using hm
        simp [eq,weight_zero]
      · rintro ⟨l,w⟩
        have z := (weight_zero_iff s).mp (Nat.eq_zero_of_le_zero w)
        rw [z,l]
        simp [basis]
    | succ d =>
      cases s with
      | nil => simp [basis]
      | cons b bs =>
        cases b <;> simp [basis,ih,weight] <;> omega

theorem basis_nodup (n d : Nat) : (basis n d).Nodup := by
  induction n generalizing d with
  | zero => simp [basis]
  | succ n ih =>
    cases d with
    | zero => simp [basis]
    | succ d =>
      rw [basis,List.nodup_append]
      refine ⟨?_,?_,?_⟩
      · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
        exact (ih (d+1)).imp (by intro a b ne eq; exact ne (List.cons.inj eq).2)
      · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
        exact (ih d).imp (by intro a b ne eq; exact ne (List.cons.inj eq).2)
      · intro a ha b hb eq
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
        exact Bool.noConfusion (List.cons.inj eq).1

theorem basis_count (n d : Nat) : (basis n d).length≤(n+1)^d := by
  induction n generalizing d with
  | zero => simp [basis]
  | succ n ih =>
    cases d with
    | zero => simp [basis]
    | succ d =>
      rw [basis,List.length_append,List.length_map,List.length_map]
      apply Nat.le_trans (Nat.add_le_add (ih (d+1)) (ih d))
      rw [Nat.pow_succ _ d,←Nat.mul_succ]
      rw [Nat.pow_succ _ d]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : n+1≤n+2) d)

theorem full_basis (n : Nat) (s : Bits) (h : s.length=n) : s∈basis n n :=
  (mem_basis n n s).mpr ⟨h,h ▸ weight_le s⟩

theorem zero_mem (n d : Nat) : List.replicate n false∈basis n d :=
  (mem_basis n d _).mpr ⟨by simp,by simp [weight_zero]⟩

end PvsNP.CNF.BooleanPolynomial.Degree
