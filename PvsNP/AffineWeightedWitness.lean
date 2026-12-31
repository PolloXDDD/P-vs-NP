import PvsNP.AffineWeightedCut

/-! Positive signed margins persist in one of two complementary cuts.
Only canonical weighted charges, not expanded intersection lists, travel
with the original forbidden events. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Weighted
open Frontier (State scalar)
structure Charged where
  problem : Problem
  charges : State

def Charged.Valid (n : Nat) (p : Charged) : Prop :=
  p.problem.Valid n ∧ Frontier.Valid n p.charges ∧ Dominates n p.problem.2 p.charges

def chargeEarly (p : Charged) : Bool :=
  scalar p.charges<(2:Int)^p.problem.1.key.free

theorem charged_zero_allowed {n : Nat} {p : Charged} (hp : p.Valid n)
    (dim : p.problem.1.key.free=0) (positive : chargeEarly p=true) :
    allowed p.problem (zeroWord p.problem.1)=true := by
  have bound := dominates_scalar hp.2.1 hp.2.2
  have m : scalar p.charges<(2:Int)^p.problem.1.key.free := by
    simpa [chargeEarly] using positive
  rw [dim] at m
  have z : card n (hit p.problem.2)=0 := by omega
  obtain ⟨len,yes⟩ := zero_word_model hp.1.1
  simp [allowed,yes,card_zero_iff.mp z _ len]

def chargedHalves (n : Nat) (p : Charged) : Option (Charged × Charged) := do
  let row ← splitRow p.problem.1
  let s ← intersect n p.problem.1 [row]
  let t ← intersect n p.problem.1 [complementRow row]
  return (⟨(s,cutEvents n row p.problem.2),cut n row p.charges⟩,
    ⟨(t,cutEvents n (complementRow row) p.problem.2),cut n (complementRow row) p.charges⟩)

theorem charged_halves_info {n : Nat} {p : Charged} (hp : p.Valid n)
    (pos : 0<p.problem.1.key.free) :
    ∃ l r,chargedHalves n p=some (l,r) ∧ l.Valid n ∧ r.Valid n ∧
      p.problem.1.key.free=l.problem.1.key.free+1 ∧ l.problem.1.key.free=r.problem.1.key.free ∧
      (2:Int)^p.problem.1.key.free=2^l.problem.1.key.free+2^r.problem.1.key.free ∧
      scalar p.charges=scalar l.charges+scalar r.charges ∧
      l.problem.2.length+l.charges.length≤p.problem.2.length+p.charges.length ∧
      r.problem.2.length+r.charges.length≤p.problem.2.length+p.charges.length ∧
      (∀ a : Bits,a.length=n → allowed l.problem a=true → allowed p.problem a=true) ∧
      (∀ a : Bits,a.length=n → allowed r.problem a=true → allowed p.problem a=true) := by
  obtain ⟨row,s,t,er,hr,es,et⟩ := split_row_exists hp.1.1 pos
  let l : Charged := ⟨(s,cutEvents n row p.problem.2),cut n row p.charges⟩
  let r : Charged := ⟨(t,cutEvents n (complementRow row) p.problem.2),cut n (complementRow row) p.charges⟩
  have hrc : (complementRow row).1.length≤n := hr
  have dim := cut_dimensions hp.1.1 hr es et
  have lv : l.Valid n := ⟨⟨intersect_valid hp.1.1 (singleton_bounded hr) es,
    cut_events_valid hr hp.1.2⟩,cut_valid hr hp.2.1,cut_dominates hr hp.1.2 hp.2.1 hp.2.2⟩
  have rv : r.Valid n := ⟨⟨intersect_valid hp.1.1 (complement_bounded hr) et,
    cut_events_valid hrc hp.1.2⟩,cut_valid hrc hp.2.1,cut_dominates hrc hp.1.2 hp.2.1 hp.2.2⟩
  have baseInt : (2:Int)^p.problem.1.key.free=2^l.problem.1.key.free+2^r.problem.1.key.free := by
    change (2:Int)^p.problem.1.key.free=2^s.key.free+2^t.key.free
    rw [dim.1,dim.2,Int.pow_succ]
    omega
  exact ⟨l,r,by simp [chargedHalves,er,es,et,l,r],lv,rv,dim.1,dim.2,
    baseInt,cut_scalar hr hp.2.1,
    Nat.add_le_add (cut_events_length n row _) (cut_length n row _),
    Nat.add_le_add (cut_events_length n (complementRow row) _) (cut_length n (complementRow row) _),
    fun _ len yes => half_inherit hp.1 hr es len yes,
    fun _ len yes => half_inherit hp.1 hrc et len yes⟩

def nextCharged (n : Nat) (p : Charged) : Option Charged :=
  match chargedHalves n p with
  | none => none
  | some (l,r) => if chargeEarly l then some l else if chargeEarly r then some r else none

theorem next_charged_info {n : Nat} {p : Charged} (hp : p.Valid n)
    (pos : 0<p.problem.1.key.free) (positive : chargeEarly p=true) :
    ∃ q,nextCharged n p=some q ∧ q.Valid n ∧ chargeEarly q=true ∧
      q.problem.1.key.free+1=p.problem.1.key.free ∧
      q.problem.2.length+q.charges.length≤p.problem.2.length+p.charges.length ∧
      ∀ a : Bits,a.length=n → allowed q.problem a=true → allowed p.problem a=true := by
  obtain ⟨l,r,e,hl,hr,dim,same,base,neg,ll,rl,li,ri⟩ := charged_halves_info hp pos
  have lt : scalar p.charges<(2:Int)^p.problem.1.key.free := by
    simpa [chargeEarly] using positive
  unfold nextCharged
  rw [e]
  by_cases yes : chargeEarly l=true
  · exact ⟨l,by simp [yes],hl,yes,dim.symm,ll,li⟩
  · have no : (2:Int)^l.problem.1.key.free≤scalar l.charges := by
      simpa [chargeEarly,Int.not_lt] using yes
    have right : chargeEarly r=true := decide_eq_true (by omega)
    exact ⟨r,by simp [yes,right],hr,right,by omega,rl,ri⟩

def chargedWitness (n : Nat) : Nat → Charged → Option Bits
  | 0,p => if allowed p.problem (zeroWord p.problem.1) then some (zeroWord p.problem.1) else none
  | fuel+1,p =>
    if allowed p.problem (zeroWord p.problem.1) then some (zeroWord p.problem.1)
    else if p.problem.1.key.free>0 && chargeEarly p then
      match nextCharged n p with
      | none => none
      | some q => chargedWitness n fuel q
    else none

theorem charged_witness_sound {n fuel : Nat} {p : Charged} {a : Bits}
    (hp : p.Valid n) (e : chargedWitness n fuel p=some a) :
    a.length=n ∧ allowed p.problem a=true := by
  induction fuel generalizing p with
  | zero =>
    rw [chargedWitness] at e
    split at e
    next yes =>
      cases e
      exact ⟨(zero_word_model hp.1.1).1,yes⟩
    next => contradiction
  | succ fuel ih =>
    rw [chargedWitness] at e
    split at e
    next yes =>
      cases e
      exact ⟨(zero_word_model hp.1.1).1,yes⟩
    next _ =>
      split at e
      next yes =>
        obtain ⟨pos,positive⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨q,eq,hq,_,_,_,inherit⟩ := next_charged_info hp (of_decide_eq_true pos) positive
        rw [eq] at e
        obtain ⟨len,ok⟩ := ih hq e
        exact ⟨len,inherit a len ok⟩
      next => contradiction

theorem charged_witness_complete {n fuel : Nat} {p : Charged}
    (hp : p.Valid n) (positive : chargeEarly p=true) (budget : p.problem.1.key.free≤fuel) :
    ∃ a,chargedWitness n fuel p=some a := by
  induction fuel generalizing p with
  | zero =>
    have dim : p.problem.1.key.free=0 := by omega
    exact ⟨zeroWord p.problem.1,by simp only [chargedWitness,charged_zero_allowed hp dim positive,ite_true]⟩
  | succ fuel ih =>
    rw [chargedWitness]
    split
    · exact ⟨zeroWord p.problem.1,rfl⟩
    next no =>
      have pos : 0<p.problem.1.key.free := by
        apply Nat.pos_of_ne_zero
        intro dim
        exact no (charged_zero_allowed hp dim positive)
      obtain ⟨q,e,hq,hpos,dim,_,_⟩ := next_charged_info hp pos positive
      have yes : (Decidable.decide (p.problem.1.key.free>0) && chargeEarly p)=true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true pos,positive⟩
      simp only [yes,ite_true,e]
      exact ih hq hpos (by omega)


/-- Intersection-request charge for the extraction stage, excluding
the initial computation of the affine base and signed charge list. -/
def chargedCost (n : Nat) : Nat → Charged → Nat
  | 0,_ => 0
  | fuel+1,p =>
    if allowed p.problem (zeroWord p.problem.1) then 0
    else if p.problem.1.key.free>0 && chargeEarly p then
      2+2*(p.problem.2.length+p.charges.length)+(match nextCharged n p with
      | none => 0
      | some q => chargedCost n fuel q)
    else 0

theorem charged_cost_bound {n fuel : Nat} {p : Charged} (hp : p.Valid n) :
    chargedCost n fuel p≤2*fuel*(p.problem.2.length+p.charges.length+1) := by
  induction fuel generalizing p with
  | zero => simp [chargedCost]
  | succ fuel ih =>
    rw [chargedCost]
    split
    · exact Nat.zero_le _
    · split
      next yes =>
        obtain ⟨pos,positive⟩ := Bool.and_eq_true_iff.mp yes
        obtain ⟨q,e,hq,_,_,le,_⟩ := next_charged_info hp (of_decide_eq_true pos) positive
        rw [e]
        have bound := ih hq
        have le' := Nat.mul_le_mul_left (2*fuel) (Nat.add_le_add_right le 1)
        have eq : 2*(fuel+1)*(p.problem.2.length+p.charges.length+1)=
          2*fuel*(p.problem.2.length+p.charges.length+1)+2*(p.problem.2.length+p.charges.length+1) := by
          rw [Nat.mul_add 2 fuel 1,Nat.mul_one,Nat.add_mul]
        change 2+2*(p.problem.2.length+p.charges.length)+chargedCost n fuel q≤_
        rw [eq]
        omega
      next => exact Nat.zero_le _


def higherCharged (n k : Nat) (p : Problem) : Charged :=
  ⟨p,signedState n k p.2⟩

theorem higher_charged_valid {n k : Nat} {p : Problem} (hp : p.Valid n)
    (h : k%2=1 ∨ level n p.2 k=[]) :
    (higherCharged n k p).Valid n :=
  ⟨hp,(signed_state_spec hp.2 k).1,signed_state_dominates hp.2 h⟩

theorem higher_charged_early {n k : Nat} {p : Problem} (hp : p.Valid n) :
    chargeEarly (higherCharged n k p)=upperTest n k p := by
  apply Bool.eq_iff_iff.mpr
  change (Decidable.decide (scalar (signedState n k p.2)<(2:Int)^p.1.key.free)=true) ↔
    (Decidable.decide (positiveMass n p.2 k<2^p.1.key.free+negativeMass n p.2 k)=true)
  rw [signed_state_scalar hp.2,decide_eq_true_eq,decide_eq_true_eq]
  have e : (↑((2:Nat)^p.1.key.free):Int)=(2:Int)^p.1.key.free := by simp
  rw [←e]
  omega

/-- Checking the weighted lookahead is enough to establish the
domination precondition. The input events remain the original list. -/
def witness (n k : Nat) (p : Problem) : Option Bits :=
  if k%2==1 || (summary n k p.2).2 then
    chargedWitness n p.1.key.free (higherCharged n k p)
  else none

theorem witness_sound {n k : Nat} {p : Problem} (hp : p.Valid n)
    {a : Bits} (e : witness n k p=some a) :
    a.length=n ∧ allowed p a=true := by
  unfold witness at e
  rw [summary_exact hp.2] at e
  split at e
  next yes =>
    have condition : k%2=1 ∨ level n p.2 k=[] := by
      rcases Bool.or_eq_true_iff.mp yes with odd | empty
      · exact .inl (beq_iff_eq.mp odd)
      · exact .inr (List.isEmpty_iff.mp empty)
    exact charged_witness_sound (higher_charged_valid hp condition) e
  next => contradiction

theorem witness_complete {n k : Nat} {p : Problem} (hp : p.Valid n)
    (cond : k%2=1 ∨ level n p.2 k=[]) (yes : upperTest n k p=true) :
    ∃ a,witness n k p=some a := by
  have hv := higher_charged_valid hp cond
  have early := (higher_charged_early hp).trans yes
  obtain ⟨a,h⟩ := charged_witness_complete hv early
    (show (higherCharged n k p).problem.1.key.free≤p.1.key.free from Nat.le_refl _)
  refine ⟨a,?_⟩
  unfold witness
  rw [summary_exact hp.2]
  have co : (k%2==1 || (level n p.2 k).isEmpty)=true := by
    apply Bool.or_eq_true_iff.mpr
    rcases cond with odd | empty
    · exact .inl (beq_iff_eq.mpr odd)
    · exact .inr (List.isEmpty_iff.mpr empty)
  simpa only [co,ite_true] using h

theorem witness_full {n : Nat} {p : Problem} (hp : p.Valid n) (hc : Contained n p)
    (sat : countForms n p.1.basis (clauses p.2)>0) :
    ∃ a,witness n p.2.length p=some a := by
  have empty := all_levels_exact hp.2
  have eq := signed_exact_mass hp.2 empty
  have eq' := allowed_card_exact hp hc
  rw [allowed_count hp] at sat
  exact witness_complete hp (.inr empty) (decide_eq_true (by omega))

end PvsNP.CNF.Affine.Union.Weighted
