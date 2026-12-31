import PvsNP.Simulation.MultiTape

/-! Class-level equivalence, not a preservation of linear time.
The simulation uses a polynomial majorant that is independent of
the input and applies to all source machines. -/
set_option autoImplicit false
namespace PvsNP

def simulationBound (k : Nat) (p : Bound) : Bound :=
  ⟨2*k*p.c*(p.c+1),2*p.k⟩

theorem simulation_bound (k : Nat) (p : Bound) (n : Nat) :
    k*(p.atSize n*(2*p.atSize n+2))≤(simulationBound k p).atSize n := by
  let a := (n+1)^p.k
  have apos : 0<a := Nat.pow_pos (by omega)
  have h : 2*(p.c*a)+2≤2*(p.c+1)*a := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
    omega
  change k*((p.c*a)*(2*(p.c*a)+2))≤2*k*p.c*(p.c+1)*(n+1)^(2*p.k)
  calc
    _ ≤ k*((p.c*a)*(2*(p.c+1)*a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = 2*k*p.c*(p.c+1)*(a*a) := by ac_rfl
    _ = _ := by
      have e : a*a=(n+1)^(2*p.k) := by
        change (n+1)^p.k*(n+1)^p.k=(n+1)^(2*p.k)
        rw [←Nat.pow_add,Nat.two_mul]
      rw [e]

theorem multi_decides_to_original {r : Nat} {m : MultiMachine r} {p : Bound} {L : Language}
    (h : MultiDecides m p L) :
    ∃ t : Machine,∃ k : Nat,0<k ∧ Decides t (simulationBound k p) L := by
  obtain ⟨t,k,hk,e⟩ := Simulation.Stacks.MultiTape.realize m
  refine ⟨t,k,hk,fun x => ?_⟩
  obtain ⟨b,yes,spec⟩ := h x
  refine ⟨b,?_,spec⟩
  have he := (e x [] (p.atSize x.length)).trans yes
  exact t.run_mono x [] (simulation_bound k p x.length) _ b he

theorem multi_inP_iff (L : Language) : MultiInP L ↔ InP L := by
  constructor
  · rintro ⟨r,m,p,h⟩
    obtain ⟨t,k,_,ok⟩ := multi_decides_to_original h
    exact ⟨t,simulationBound k p,ok⟩
  · exact inP_multi

/-- Same polynomial-time class even if the source is restricted
to exactly any positive number of work tapes. -/
def FixedMultiInP (r : Nat) (L : Language) : Prop :=
  ∃ (m : MultiMachine r) (p : Bound),MultiDecides m p L

end PvsNP
