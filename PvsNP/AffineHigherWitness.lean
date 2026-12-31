import PvsNP.AffineBonferroni

/-! Every certified odd-order or exact signed hierarchy is an input
to the verified one-path charged witness algorithm. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union

def higherCharged (n k : Nat) (p : Problem) : Charged :=
  let q := signedLevels n p.2 k
  ⟨(p.1,q.1),q.2⟩

theorem higher_charged_valid {n k : Nat} {p : Problem} (hp : p.Valid n)
    (pos : 0<k) (e : k%2=1 ∨ level n p.2 k=[]) :
    (higherCharged n k p).Valid n := by
  obtain ⟨h1,h2⟩ := signed_levels_valid hp.2 k
  refine ⟨⟨hp.1,h1⟩,h2,?_⟩
  rcases e with odd | empty
  · exact signed_upper_dominates hp.2 odd
  · exact signed_exact_dominates hp.2 pos empty

theorem higher_charged_allowed {n k : Nat} {p : Problem} (hp : p.Valid n)
    (pos : 0<k) {a : Bits} (len : a.length=n) :
    allowed (higherCharged n k p).problem a=allowed p a := by
  change (systemTest p.1.basis a && !hit (signedLevels n p.2 k).1 a)=
    (systemTest p.1.basis a && !hit p.2 a)
  rw [signed_hit_exact hp.2 len pos]

def higherWitness (n k : Nat) (p : Problem) : Option Bits :=
  if k>0 && (k%2==1 || (level n p.2 k).isEmpty) then
    chargedWitness n p.1.key.free (higherCharged n k p)
  else none

theorem higher_witness_sound {n k : Nat} {p : Problem} (hp : p.Valid n)
    {a : Bits} (e : higherWitness n k p=some a) :
    a.length=n ∧ allowed p a=true := by
  unfold higherWitness at e
  split at e
  next yes =>
    obtain ⟨pos,cond⟩ := Bool.and_eq_true_iff.mp yes
    have positive : 0<k := of_decide_eq_true pos
    have condition : k%2=1 ∨ level n p.2 k=[] := by
      rcases Bool.or_eq_true_iff.mp cond with odd | empty
      · exact .inl (beq_iff_eq.mp odd)
      · exact .inr (List.isEmpty_iff.mp empty)
    obtain ⟨len,ok⟩ := charged_witness_sound (higher_charged_valid hp positive condition) e
    exact ⟨len,by rwa [higher_charged_allowed hp positive len] at ok⟩
  next => contradiction

theorem higher_witness_complete {n k : Nat} {p : Problem} (hp : p.Valid n)
    (pos : 0<k) (cond : k%2=1 ∨ level n p.2 k=[])
    (yes : upperTest n k p=true) :
    ∃ a,higherWitness n k p=some a := by
  have hv := higher_charged_valid hp pos cond
  have early : chargeEarly (higherCharged n k p)=true := yes
  obtain ⟨a,h⟩ := charged_witness_complete hv early
    (show (higherCharged n k p).problem.1.key.free≤p.1.key.free from Nat.le_refl _)
  refine ⟨a,?_⟩
  unfold higherWitness
  have co : (k%2==1 || (level n p.2 k).isEmpty)=true := by
    apply Bool.or_eq_true_iff.mpr
    rcases cond with odd | empty
    · exact .inl (beq_iff_eq.mpr odd)
    · exact .inr (List.isEmpty_iff.mpr empty)
  simp only [decide_eq_true pos,co,Bool.and_true,ite_true]
  exact h

theorem higher_witness_exact {n k : Nat} {p : Problem} (hp : p.Valid n) (hc : Contained n p)
    (pos : 0<k) (empty : level n p.2 k=[])
    (sat : countForms n p.1.basis (clauses p.2)>0) :
    ∃ a,higherWitness n k p=some a := by
  have eq := signed_exact_mass hp.2 empty
  have eq' := allowed_card_exact hp hc
  rw [allowed_count hp] at sat
  have yes : upperTest n k p=true := decide_eq_true (by omega)
  exact higher_witness_complete hp pos (.inr empty) yes

def higherDecision (n k : Nat) (rs : System) (f : FormCNF) : Bool :=
  match prepare n rs f with
  | none => false
  | some p =>
    match higherTest n k p with
    | some b => b
    | none => fusedOrderedCount n p.1.basis (clauses p.2)>0

theorem higher_decision_exact {n k : Nat} {rs : System} {f : FormCNF}
    (hr : Bounded n rs) (hf : FormBounded n f) :
    higherDecision n k rs f=true ↔ countForms n rs f>0 := by
  unfold higherDecision
  cases e : prepare n rs f with
  | none => simp [count_no_base hr hf e]
  | some p =>
    have hh := prepare_info hr hf
    have hp := hh.1 p e
    have hc := (hh.2.1 p e).1
    rw [←count_prepared hr hf e]
    change (match higherTest n k p with
      | some b => b
      | none => Decidable.decide (fusedOrderedCount n p.1.basis (clauses p.2)>0))=true ↔ _
    cases ep : higherTest n k p with
    | some b => exact higher_test_sound hp hc ep
    | none =>
      change Decidable.decide (fusedOrderedCount n p.1.basis (clauses p.2)>0)=true ↔ _
      rw [decide_eq_true_eq,fused_ordered_exact hp.1.1 (clauses_bounded hp.2)]
      exact Int.natCast_pos

def higherSAT (cap n k : Nat) (f : Formula) : Bool :=
  if test f (fun _ => false) || test f (fun _ => true) then true else
  match buildPlan n (extract cap n f) with
  | none => false
  | some p =>
    if test f (ParityProjection.value (p.run [])) then true
    else higherDecision p.freeCount k [] (compileForms p.forms (nonlinear cap n f))

theorem higher_sat_equiv (cap n k : Nat) (f : Formula) :
    higherSAT cap n k f=inferredSAT cap n f := by
  unfold higherSAT inferredSAT
  split
  · rfl
  · cases e : buildPlan n (extract cap n f)
    · rfl
    · next p =>
      change (if test f (ParityProjection.value (p.run [])) then true else
          higherDecision p.freeCount k [] (compileForms p.forms (nonlinear cap n f)))=
        (if test f (ParityProjection.value (p.run [])) then true else
          inferredDecision p.freeCount [] (compileForms p.forms (nonlinear cap n f)))
      split
      · rfl
      · apply Bool.eq_iff_iff.mpr
        rw [higher_decision_exact (by simp [Bounded]) (compiled_forms_bounded p _),
          inferred_decision_exact (by simp [Bounded]) (compiled_forms_bounded p _)]

def decideHigher (cap k : Nat) (f : Formula) : Bool :=
  let g := (DecisionSimplify.preprocess f).1
  higherSAT cap (compactNames g).length k (compactCNF g)

theorem decide_higher_correct (cap k : Nat) (f : Formula) :
    decideHigher cap k f=true ↔ Satisfiable f := by
  unfold decideHigher
  rw [higher_sat_equiv]
  exact decide_inferred_correct cap f

/-- Number of retained indexed subsets at all positive levels up to k. -/
def binomSum (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => binomSum m k+binom m (k+1)

theorem signed_levels_length (n : Nat) (es : Events) (k : Nat) :
    (signedLevels n es k).1.length+(signedLevels n es k).2.length≤binomSum es.length k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [signedLevels,binomSum]
    have le := level_length n es k
    split
    · simp only [List.length_append]
      omega
    · simp only [List.length_append]
      omega

theorem higher_witness_cost_bound {n k : Nat} {p : Problem} (hp : p.Valid n)
    (pos : 0<k) (cond : k%2=1 ∨ level n p.2 k=[]) :
    chargedCost n p.1.key.free (higherCharged n k p)≤
      2*p.1.key.free*(binomSum p.2.length k+1) := by
  have hv := higher_charged_valid hp pos cond
  have b := charged_cost_bound (fuel:=p.1.key.free) hv
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.add_le_add_right (signed_levels_length n p.2 k) 1))

end PvsNP.CNF.Affine.Union
