import PvsNP.AffineAlternating

/-! Both directions of the finite Bonferroni bound. The coefficients
are realized by lists of affine spaces, so each scalar is computed
from Gaussian cardinalities, not from enumerated words. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open DecisionDiagram.Branching.CoverTable.Signed (total indicator total_add total_congr)

def positiveMass (n : Nat) (es : Events) (k : Nat) := mass (signedLevels n es k).1
def negativeMass (n : Nat) (es : Events) (k : Nat) := mass (signedLevels n es k).2

theorem signed_upper_mass {n : Nat} {es : Events} (he : Valid n es)
    {k : Nat} (odd : k%2=1) :
    negativeMass n es k+card n (hit es)≤positiveMass n es k := by
  obtain ⟨hp,hn⟩ := signed_levels_valid he k
  have le := dominates_count hp hn (signed_upper_dominates he odd)
  have p : 0<k := by omega
  have eq := card_congr (fun _ len => signed_hit_exact he len p)
  rw [eq] at le
  exact le

theorem signed_lower_mass {n : Nat} {es : Events} (he : Valid n es)
    {k : Nat} (even : k%2=0) :
    positiveMass n es k≤negativeMass n es k+card n (hit es) := by
  obtain ⟨hp,hn⟩ := signed_levels_valid he k
  have le : total n (fun a => Int.ofNat (multiplicity (signedLevels n es k).1 a))≤
      total n (fun a => Int.ofNat (multiplicity (signedLevels n es k).2 a)+indicator (hit es a)) := by
    apply PvsNP.CNF.Affine.Union.total_le
    intro a len
    have h := alt_lower (multiplicity es a) k even
    rw [hit_indicator es a,←signed_levels_value he k a len] at h
    change (↑(multiplicity (signedLevels n es k).1 a):Int)-↑(multiplicity (signedLevels n es k).2 a)≤_ at h
    change (↑(multiplicity (signedLevels n es k).1 a):Int)≤↑(multiplicity (signedLevels n es k).2 a)+_
    cases e : hit es a <;> simp [e,indicator] at h ⊢ <;> omega
  rw [total_add,mass_total hp,mass_total hn,total_filter_length] at le
  change (↑(positiveMass n es k):Int)≤↑(negativeMass n es k)+↑(card n (hit es)) at le
  omega

theorem signed_exact_mass {n : Nat} {es : Events} (he : Valid n es)
    {k : Nat} (empty : level n es k=[]) :
    positiveMass n es k=negativeMass n es k+card n (hit es) := by
  obtain ⟨hp,hn⟩ := signed_levels_valid he k
  have eq : total n (fun a => Int.ofNat (multiplicity (signedLevels n es k).1 a))=
      total n (fun a => Int.ofNat (multiplicity (signedLevels n es k).2 a)+indicator (hit es a)) := by
    apply total_congr
    intro a len
    have h := alt_exact ((level_empty_iff he k).mp empty a len)
    rw [hit_indicator es a,←signed_levels_value he k a len] at h
    change (↑(multiplicity (signedLevels n es k).1 a):Int)-↑(multiplicity (signedLevels n es k).2 a)=_ at h
    change (↑(multiplicity (signedLevels n es k).1 a):Int)=↑(multiplicity (signedLevels n es k).2 a)+_
    cases e : hit es a <;> simp [e,indicator] at h ⊢ <;> omega
  rw [total_add,mass_total hp,mass_total hn,total_filter_length] at eq
  change (↑(positiveMass n es k):Int)=↑(negativeMass n es k)+↑(card n (hit es)) at eq
  omega

def upperTest (n k : Nat) (p : Problem) : Bool :=
  positiveMass n p.2 k<2^p.1.key.free+negativeMass n p.2 k

def lowerTest (n k : Nat) (p : Problem) : Bool :=
  2^p.1.key.free+negativeMass n p.2 k≤positiveMass n p.2 k

theorem higher_sat {n k : Nat} {p : Problem} (hp : p.Valid n) (hc : Contained n p)
    (e : k%2=1 ∨ level n p.2 k=[]) (yes : upperTest n k p=true) :
    countForms n p.1.basis (clauses p.2)>0 := by
  have le : negativeMass n p.2 k+card n (hit p.2)≤positiveMass n p.2 k := by
    rcases e with odd | empty
    · exact signed_upper_mass hp.2 odd
    · exact Nat.le_of_eq (signed_exact_mass hp.2 empty).symm
  have eq := allowed_card_exact hp hc
  have h : positiveMass n p.2 k<2^p.1.key.free+negativeMass n p.2 k := of_decide_eq_true yes
  rw [allowed_count hp]
  omega

theorem higher_unsat {n k : Nat} {p : Problem} (hp : p.Valid n) (hc : Contained n p)
    (e : k%2=0 ∨ level n p.2 k=[]) (yes : lowerTest n k p=true) :
    countForms n p.1.basis (clauses p.2)=0 := by
  have le : positiveMass n p.2 k≤negativeMass n p.2 k+card n (hit p.2) := by
    rcases e with even | empty
    · exact signed_lower_mass hp.2 even
    · exact Nat.le_of_eq (signed_exact_mass hp.2 empty)
  have eq := allowed_card_exact hp hc
  have h : 2^p.1.key.free+negativeMass n p.2 k≤positiveMass n p.2 k := of_decide_eq_true yes
  rw [allowed_count hp]
  omega

/-- Exact scalar count when the next intersection level is empty. -/
def higherCount (n k : Nat) (p : Problem) : Option Nat :=
  if (level n p.2 k).isEmpty then
    some (2^p.1.key.free+negativeMass n p.2 k-positiveMass n p.2 k)
  else none

theorem higher_count_sound {n k c : Nat} {p : Problem} (hp : p.Valid n) (hc : Contained n p)
    (e : higherCount n k p=some c) :
    c=countForms n p.1.basis (clauses p.2) := by
  unfold higherCount at e
  split at e
  next yes =>
    have empty := List.isEmpty_iff.mp yes
    have eq := signed_exact_mass hp.2 empty
    have eq' := allowed_card_exact hp hc
    have q := Option.some.inj e
    rw [allowed_count hp]
    omega
  next => contradiction

/-- Three-valued result: never classify an unresolved residual. -/
def higherTest (n k : Nat) (p : Problem) : Option Bool :=
  let exactLevel := (level n p.2 k).isEmpty
  if (k%2==1 || exactLevel) && upperTest n k p then some true
  else if (k%2==0 || exactLevel) && lowerTest n k p then some false
  else none

theorem higher_test_sound {n k : Nat} {p : Problem} (hp : p.Valid n) (hc : Contained n p)
    {b : Bool} (e : higherTest n k p=some b) :
    b=true ↔ countForms n p.1.basis (clauses p.2)>0 := by
  unfold higherTest at e
  dsimp only at e
  split at e
  next yes =>
    have h := Bool.and_eq_true_iff.mp yes
    have cond : k%2=1 ∨ level n p.2 k=[] := by
      rcases Bool.or_eq_true_iff.mp h.1 with odd | exactLevel
      · exact Or.inl (beq_iff_eq.mp odd)
      · exact Or.inr (List.isEmpty_iff.mp exactLevel)
    cases e
    exact ⟨fun _ => higher_sat hp hc cond h.2,fun _ => rfl⟩
  next _ =>
    split at e
    next yes =>
      have h := Bool.and_eq_true_iff.mp yes
      have cond : k%2=0 ∨ level n p.2 k=[] := by
        rcases Bool.or_eq_true_iff.mp h.1 with even | exactLevel
        · exact Or.inl (beq_iff_eq.mp even)
        · exact Or.inr (List.isEmpty_iff.mp exactLevel)
      cases e
      have z := higher_unsat hp hc cond h.2
      simp [z]
    next => contradiction

theorem higher_test_complete {n k : Nat} {p : Problem}
    (empty : level n p.2 k=[]) : (higherTest n k p).isSome=true := by
  unfold higherTest
  simp only [empty,List.isEmpty, Bool.or_true,Bool.true_and]
  unfold upperTest lowerTest
  by_cases lt : positiveMass n p.2 k<2^p.1.key.free+negativeMass n p.2 k
  · simp [lt]
  · have le : 2^p.1.key.free+negativeMass n p.2 k≤positiveMass n p.2 k := by omega
    simp [lt,le]

end PvsNP.CNF.Affine.Union
