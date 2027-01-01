import PvsNP.BooleanPCTraceIncidence

/-! Integer form of the asymmetric size-degree argument. The
zero branch removes at least a (b+1)/n fraction of high monomial
occurrences, while the one branch never increases their number.
Both remove a high-support variable. No real analysis or assumed
polynomial-calculus tradeoff theorem is used. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree

theorem Chronological.recap {n d e : Nat} {inputs rows : List Poly}
    (h : Chronological n d inputs rows) (cap : ∀ p∈rows,degreeOK n e p=true) :
    Chronological n e inputs rows := by
  induction h with
  | nil => exact .nil
  | @snoc rows r _ rule _ norm ih =>
    exact .snoc (ih (fun p hp => cap p (List.mem_append_left _ hp))) rule
      (cap r (by simp)) norm

theorem high_drop_scaled {n b i : Nat} {rows : List Poly} (bn : b≤n)
    (choice : b*highCount b rows≤n*highIncidence b i rows) :
    n*highCount b (restrictedRows i false rows)≤(n-b)*highCount b rows := by
  have drop := high_count_zero_drop b i rows
  have mul := Nat.mul_le_mul_left n drop
  rw [Nat.mul_add] at mul
  have eq : n*highCount b rows=(n-b)*highCount b rows+b*highCount b rows := by
    rw [←Nat.add_mul,Nat.sub_add_cancel bn]
  omega

theorem zero_resource_decreases {n k t S U : Nat} (_np : 0<n)
    (drop : n*U≤k*S) (bound : S*k^(t+1)<n^(t+1)) :
    U*k^t<n^t := by
  have le := Nat.mul_le_mul_right (k^t) drop
  have a : (n*U)*k^t=n*(U*k^t) := by ac_rfl
  have b : (k*S)*k^t=S*k^(t+1) := by rw [Nat.pow_succ]; ac_rfl
  rw [a,b] at le
  have lt := Nat.lt_of_le_of_lt le bound
  rw [Nat.pow_succ, Nat.mul_comm (n^t) n] at lt
  exact Nat.lt_of_mul_lt_mul_left lt

/-- The integer resource invariant implies a capped refutation.
The full proof may have arbitrary degree d; only the number of
high-degree occurrences and the input degree b matter. -/
theorem size_degree_resource {n b d t : Nat} {inputs rows : List Poly}
    (bn : b+1≤n) (trace : RefutingTrace n d inputs rows)
    (premises : ∀ p∈inputs,degreeOK n b p=true)
    (bound : highCount (b+1) rows*(n-(b+1))^t<n^t) :
    Derivable n (b+t) inputs (constant n 1) := by
  let k := b+1
  generalize hm : (highVariables n k rows).length=a
  induction a using Nat.strongRecOn generalizing t inputs rows d with
  | ind a ih =>
    by_cases no : highCount k rows=0
    · have cap := no_high_cap (fun p hp => degreeOK_fits (trace.1.cap p hp)) no
      have ref : RefutingTrace n b inputs rows := ⟨trace.1.recap cap,trace.2⟩
      exact (ref.derive premises).weaken (by omega)
    · have tp : 0<t := by
        cases t with
        | zero => simp at bound; exact False.elim (no (by omega))
        | succ j => omega
      obtain ⟨u,rfl⟩ : ∃ u,t=u+1 := ⟨t-1,by omega⟩
      have npos : 0<n := by omega
      have positive : 0<k*highCount k rows := Nat.mul_pos (by omega) (by omega)
      obtain ⟨i,hi,choice⟩ := high_incidence_choice (high_pool_fit (b := k) trace.1) positive
      have incpos : 0<highIncidence k i rows := by
        by_cases e : highIncidence k i rows=0
        · rw [e,Nat.mul_zero] at choice
          omega
        · omega
      have active : i∈highVariables n k rows := high_variables_mem.mpr ⟨hi,incpos⟩
      let D := max b d
      have raised : RefutingTrace n D inputs rows :=
        ⟨trace.1.recap (fun p hp => cap_mono (trace.1.cap p hp) (Nat.le_max_right _ _)),trace.2⟩
      have inputcap : ∀ p∈inputs,degreeOK n D p=true :=
        fun p hp => cap_mono (premises p hp) (Nat.le_max_left _ _)
      have trace0 := raised.restrict inputcap hi false
      have trace1 := raised.restrict inputcap hi true
      have prem (v : Bool) : ∀ p∈restrictedInputs i v inputs,degreeOK n b p=true := by
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact restricted_cap (premises q hq) i v
      have drop := high_drop_scaled (n := n) (b := k) bn choice
      have bound0 := zero_resource_decreases npos drop bound
      have le := Nat.mul_le_mul_right ((n-k)^(u+1)) (high_count_restrict k i true rows)
      have bound1 := Nat.lt_of_le_of_lt le bound
      have small (v : Bool) : (highVariables n k (restrictedRows i v rows)).length<a := by
        rw [←hm]
        exact high_variables_restrict active
      have left := ih _ (small false) trace0 (prem false) bound0 rfl
      have right := ih _ (small true) trace1 (prem true) bound1 rfl
      have result := asymmetric_merge hi (fun p hp => cap_mono (premises p hp) (by omega : b≤b+u)) left right
      simpa [Nat.add_assoc] using result

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
