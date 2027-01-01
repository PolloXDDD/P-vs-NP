import PvsNP.AffineDualComplete

/-! Structural resource accounting for provenance-tracked Gaussian
elimination. Each row addition processes its coefficient vector,
one RHS bit, and one fixed-length provenance vector. This does not
assign unit cost to an arbitrary exponentially large integer. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Dual

theorem reduce_length_tagged (ts : List Tagged) (p : Option Tagged) :
    (reduceTagged ts p).length=ts.length := by
  cases p <;> simp [reduceTagged]

theorem init_length (rs : System) : (init rs).length=rs.length := by
  have h := congrArg List.length (init_projection rs)
  simpa using h

def stage (ts : List Tagged) : Nat :=
  match pivot ts with
  | none => 0
  | some _ => (ts.filter fun t => head t.eqn).length

theorem stage_bound (ts : List Tagged) : stage ts≤ts.length := by
  unfold stage
  split
  · omega
  · exact List.length_filter_le _ _

def additions : Nat → List Tagged → Nat
  | 0,_ => 0
  | n+1,ts => stage ts+additions n (reduceTagged ts (pivot ts))

theorem additions_bound (n : Nat) (ts : List Tagged) :
    additions n ts≤n*ts.length := by
  induction n generalizing ts with
  | zero => simp [additions]
  | succ n ih =>
    have h := ih (reduceTagged ts (pivot ts))
    rw [reduce_length_tagged] at h
    have b := stage_bound ts
    simp only [additions,Nat.succ_mul]
    omega

/-- In any reachable stage the two added provenance words both have
exactly the original row count. Every coefficient word fits the
remaining width; one additional bit is the RHS. -/
theorem plus_size {rs : System} {k n : Nat} {p t : Tagged}
    (hp : Invariant rs k p) (ht : Invariant rs k t)
    (bp : p.eqn.1.length≤n) (bt : t.eqn.1.length≤n) :
    (plus p t).mask.length=rs.length ∧ (plus p t).eqn.1.length≤n := by
  refine ⟨(plus_invariant hp ht).1,?_⟩
  change (addBits p.eqn.1 t.eqn.1).length≤n
  rw [add_bits_length]
  exact Nat.max_le.mpr ⟨bp,bt⟩

/-- Count Boolean positions charged to all additions, including
the RHS and the provenance bits. A conservative upper bound uses
the original width throughout the entire descent. -/
def charge : Nat → Nat → List Tagged → Nat
  | 0,_,_ => 0
  | n+1,m,ts => (n+2+m)*stage ts+charge n m (reduceTagged ts (pivot ts))

theorem charge_bound (n m : Nat) (ts : List Tagged) :
    charge n m ts≤(n+1+m)*(n*ts.length) := by
  induction n generalizing ts with
  | zero => simp [charge]
  | succ n ih =>
    have h := ih (reduceTagged ts (pivot ts))
    rw [reduce_length_tagged] at h
    have a := Nat.mul_le_mul_left (n+2+m) (stage_bound ts)
    have b : (n+1+m)*(n*ts.length)≤(n+2+m)*(n*ts.length) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [charge]
    have e : (n+1+1+m)*((n+1)*ts.length)=(n+2+m)*(n*ts.length)+(n+2+m)*ts.length := by
      rw [Nat.add_mul n 1,Nat.one_mul,Nat.mul_add]
    rw [e]
    omega

theorem generator_charge (n : Nat) (rs : System) :
    charge n rs.length (init rs)≤(n+1+rs.length)*(n*rs.length) := by
  simpa [init_length] using charge_bound n rs.length (init rs)

theorem generated_mask_length {n : Nat} {rs : System} {mask : Bits}
    (bd : Bounded n rs) (e : generate n rs=some mask) :
    mask.length=rs.length ∧ (pick rs mask).length≤rs.length :=
  ⟨(generated_certificate bd e).1,pick_length rs mask⟩

end PvsNP.CNF.Affine.Dual
