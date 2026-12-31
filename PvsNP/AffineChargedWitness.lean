import PvsNP.AffineTreeCharges

/-! Preserve the selected pair intersections as signed charges while
splitting the feasible affine base. The positive margin is additive
even when the ordinary union bound fails. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union

theorem cut_multiplicity {n : Nat} {r : Row} {es : Events} {a : Bits}
    (hr : r.1.length≤n) (he : Valid n es) (len : a.length=n) :
    multiplicity (cutEvents n r es) a=if rowTest r a then multiplicity es a else 0 := by
  induction es with
  | nil => simp [multiplicity,cutEvents]
  | cons s es ih =>
    have q := intersect_exact (he s (by simp)) (singleton_bounded hr) len
    rw [singleton_system_test] at q
    have ht : Valid n es := fun t ht => he t (by simp [ht])
    unfold cutEvents
    rw [List.filterMap_cons]
    cases e : intersect n s [r] with
    | none =>
      rw [e] at q
      change false=(systemTest s.basis a && rowTest r a) at q
      change multiplicity (cutEvents n r es) a=if rowTest r a then multiplicity (s::es) a else 0
      rw [ih ht,multiplicity_cons]
      cases ep : rowTest r a <;> cases es' : systemTest s.basis a <;> simp [ep,es'] at q ⊢
    | some t =>
      rw [e] at q
      change systemTest t.basis a=(systemTest s.basis a && rowTest r a) at q
      change multiplicity (t::cutEvents n r es) a=if rowTest r a then multiplicity (s::es) a else 0
      rw [multiplicity_cons,multiplicity_cons,q,ih ht]
      cases rowTest r a <;> cases systemTest s.basis a <;> rfl

theorem cut_dominates {n : Nat} {r : Row} {es cs : Events}
    (hr : r.1.length≤n) (he : Valid n es) (hc : Valid n cs)
    (h : Dominates n es cs) : Dominates n (cutEvents n r es) (cutEvents n r cs) := by
  intro a len
  rw [cut_multiplicity hr he len,cut_multiplicity hr hc len,cut_hit hr he len]
  cases e : rowTest r a
  · simp
  · simpa [e] using h a len

structure Charged where
  problem : Problem
  negative : Events

def Charged.Valid (n : Nat) (p : Charged) : Prop :=
  p.problem.Valid n ∧ Union.Valid n p.negative ∧ Dominates n p.problem.2 p.negative

def chargeEarly (p : Charged) : Bool :=
  mass p.problem.2<2^p.problem.1.key.free+mass p.negative

def treeCharged (n : Nat) (p : Problem) : Charged := ⟨p,charges n p.2⟩

theorem tree_charged_valid {n : Nat} {p : Problem} (hp : p.Valid n) :
    (treeCharged n p).Valid n := ⟨hp,charges_valid hp.2,charges_dominate hp.2⟩

theorem tree_charged_early {n : Nat} {p : Problem} (hp : p.Valid n) :
    chargeEarly (treeCharged n p)=overlapEarly n p := by
  have eq := charges_mass hp.2
  apply Bool.eq_iff_iff.mpr
  change (Decidable.decide (mass p.2<2^p.1.key.free+mass (charges n p.2))=true) ↔
    Decidable.decide (treeBound n p.2<2^p.1.key.free)=true
  rw [decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem charged_zero_allowed {n : Nat} {p : Charged} (hp : p.Valid n)
    (dim : p.problem.1.key.free=0) (positive : chargeEarly p=true) :
    allowed p.problem (zeroWord p.problem.1)=true := by
  have bound := dominates_count hp.1.2 hp.2.1 hp.2.2
  have m : mass p.problem.2<2^p.problem.1.key.free+mass p.negative := by
    simpa [chargeEarly] using positive
  rw [dim] at m
  have z : card n (hit p.problem.2)=0 := by omega
  obtain ⟨len,yes⟩ := zero_word_model hp.1.1
  simp [allowed,yes,card_zero_iff.mp z _ len]

def chargedHalves (n : Nat) (p : Charged) : Option (Charged × Charged) := do
  let row ← splitRow p.problem.1
  let s ← intersect n p.problem.1 [row]
  let t ← intersect n p.problem.1 [complementRow row]
  return (⟨(s,cutEvents n row p.problem.2),cutEvents n row p.negative⟩,
    ⟨(t,cutEvents n (complementRow row) p.problem.2),cutEvents n (complementRow row) p.negative⟩)

theorem charged_halves_info {n : Nat} {p : Charged} (hp : p.Valid n)
    (pos : 0<p.problem.1.key.free) :
    ∃ l r,chargedHalves n p=some (l,r) ∧ l.Valid n ∧ r.Valid n ∧
      p.problem.1.key.free=l.problem.1.key.free+1 ∧ l.problem.1.key.free=r.problem.1.key.free ∧
      (2:Nat)^p.problem.1.key.free=2^l.problem.1.key.free+2^r.problem.1.key.free ∧
      mass p.problem.2=mass l.problem.2+mass r.problem.2 ∧
      mass p.negative=mass l.negative+mass r.negative ∧
      l.problem.2.length+l.negative.length≤p.problem.2.length+p.negative.length ∧
      r.problem.2.length+r.negative.length≤p.problem.2.length+p.negative.length ∧
      (∀ a : Bits,a.length=n → allowed l.problem a=true → allowed p.problem a=true) ∧
      (∀ a : Bits,a.length=n → allowed r.problem a=true → allowed p.problem a=true) := by
  obtain ⟨row,s,t,er,hr,es,et⟩ := split_row_exists hp.1.1 pos
  let l : Charged := ⟨(s,cutEvents n row p.problem.2),cutEvents n row p.negative⟩
  let r : Charged := ⟨(t,cutEvents n (complementRow row) p.problem.2),cutEvents n (complementRow row) p.negative⟩
  have hrc : (complementRow row).1.length≤n := hr
  have dim := cut_dimensions hp.1.1 hr es et
  have lv : l.Valid n := ⟨⟨intersect_valid hp.1.1 (singleton_bounded hr) es,
    cut_events_valid hr hp.1.2⟩,cut_events_valid hr hp.2.1,cut_dominates hr hp.1.2 hp.2.1 hp.2.2⟩
  have rv : r.Valid n := ⟨⟨intersect_valid hp.1.1 (complement_bounded hr) et,
    cut_events_valid hrc hp.1.2⟩,cut_events_valid hrc hp.2.1,cut_dominates hrc hp.1.2 hp.2.1 hp.2.2⟩
  exact ⟨l,r,by simp [chargedHalves,er,es,et,l,r],lv,rv,dim.1,dim.2,
    cut_cardinality hp.1.1 hr es et,split_mass hr hp.1.2,split_mass hr hp.2.1,
    Nat.add_le_add (cut_events_length n row _) (cut_events_length n row _),
    Nat.add_le_add (cut_events_length n (complementRow row) _) (cut_events_length n (complementRow row) _),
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
      q.problem.2.length+q.negative.length≤p.problem.2.length+p.negative.length ∧
      ∀ a : Bits,a.length=n → allowed q.problem a=true → allowed p.problem a=true := by
  obtain ⟨l,r,e,hl,hr,dim,same,base,plus,neg,ll,rl,li,ri⟩ := charged_halves_info hp pos
  have lt : mass p.problem.2<2^p.problem.1.key.free+mass p.negative := by
    simpa [chargeEarly] using positive
  unfold nextCharged
  rw [e]
  by_cases yes : chargeEarly l=true
  · exact ⟨l,by simp [yes],hl,yes,dim.symm,ll,li⟩
  · have no : 2^l.problem.1.key.free+mass l.negative≤mass l.problem.2 := by
      simpa [chargeEarly,Nat.not_lt] using yes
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

def treeWitness (n : Nat) (p : Problem) : Option Bits :=
  chargedWitness n p.1.key.free (treeCharged n p)

theorem tree_witness_sound {n : Nat} {p : Problem} {a : Bits}
    (hp : p.Valid n) (e : treeWitness n p=some a) :
    a.length=n ∧ allowed p a=true := charged_witness_sound (tree_charged_valid hp) e

theorem tree_witness_complete {n : Nat} {p : Problem} (hp : p.Valid n)
    (positive : overlapEarly n p=true) : ∃ a,treeWitness n p=some a :=
  charged_witness_complete (tree_charged_valid hp) ((tree_charged_early hp).trans positive) (Nat.le_refl _)

end PvsNP.CNF.Affine.Union

namespace PvsNP.CNF.Affine.Union

/-- Intersection-request charge for the extraction stage, excluding
the initial computation of the affine base and signed charge list. -/
def chargedCost (n : Nat) : Nat → Charged → Nat
  | 0,_ => 0
  | fuel+1,p =>
    if allowed p.problem (zeroWord p.problem.1) then 0
    else if p.problem.1.key.free>0 && chargeEarly p then
      2+2*(p.problem.2.length+p.negative.length)+(match nextCharged n p with
      | none => 0
      | some q => chargedCost n fuel q)
    else 0

theorem charged_cost_bound {n fuel : Nat} {p : Charged} (hp : p.Valid n) :
    chargedCost n fuel p≤2*fuel*(p.problem.2.length+p.negative.length+1) := by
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
        have eq : 2*(fuel+1)*(p.problem.2.length+p.negative.length+1)=
          2*fuel*(p.problem.2.length+p.negative.length+1)+2*(p.problem.2.length+p.negative.length+1) := by
          rw [Nat.mul_add 2 fuel 1,Nat.mul_one,Nat.add_mul]
        change 2+2*(p.problem.2.length+p.negative.length)+chargedCost n fuel q≤_
        rw [eq]
        omega
      next => exact Nat.zero_le _

theorem tree_witness_cost_bound {n : Nat} {p : Problem} (hp : p.Valid n) :
    chargedCost n p.1.key.free (treeCharged n p)≤2*p.1.key.free*(2*p.2.length+1) := by
  have h := charged_cost_bound (fuel:=p.1.key.free) (tree_charged_valid hp)
  change chargedCost n p.1.key.free (treeCharged n p)≤2*p.1.key.free*(p.2.length+(charges n p.2).length+1) at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (by have e := charges_length n p.2; omega))

end PvsNP.CNF.Affine.Union
