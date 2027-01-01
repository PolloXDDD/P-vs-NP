import PvsNP.BooleanPCIdeal

/-! Local elimination of an input clause using a private variable
outside a chosen maximum-degree support. This supplies the
restriction step in a local-support proof-complexity argument.
It is not in itself a full degree lower bound for dynamic PC. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)

def Avoids (i : Nat) (f : Formula) : Prop := ∀ c∈f,∀ l∈c,l.index≠i

theorem clause_set_away (a : Bits) (i : Nat) (b : Bool) (c : Clause)
    (away : ∀ l∈c,l.index≠i) : clauseSat (a.set i b) c=clauseSat a c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    have eq : litSat (a.set i b) l=litSat a l := by
      unfold litSat
      rw [List.getElem?_set_ne (Ne.symm (away l (by simp)))]
    change (litSat (a.set i b) l || clauseSat (a.set i b) cs)=_
    rw [eq,ih (fun l hl => away l (by simp [hl]))]
    rfl

theorem formula_set_away (a : Bits) (i : Nat) (b : Bool) (f : Formula)
    (away : Avoids i f) : formulaSat (a.set i b) f=formulaSat a f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    change (clauseSat (a.set i b) c && formulaSat (a.set i b) cs)=_
    rw [clause_set_away a i b c (away c (by simp)),
      ih (fun c hc => away c (by simp [hc]))]
    rfl

theorem formula_append (a : Bits) (f g : Formula) :
    formulaSat a (f++g)=(formulaSat a f && formulaSat a g) := by
  simp [formulaSat,List.all_append]

theorem private_clause_set {n : Nat} {a : Bits} {pre post : Formula} {c : Clause} {l : Literal}
    (al : a.length=n) (hl : l.index<n) (mem : l∈c)
    (away : Avoids l.index (pre++post)) (sat : formulaSat a (pre++post)=true) :
    formulaSat (a.set l.index l.positive) (pre++c::post)=true := by
  have same := formula_set_away a l.index l.positive (pre++post) away
  rw [sat] at same
  have pieces := Bool.and_eq_true_iff.mp (by rwa [formula_append] at same)
  have yes : clauseSat (a.set l.index l.positive) c=true := by
    apply List.any_eq_true.mpr
    refine ⟨l,mem,?_⟩
    unfold litSat
    rw [List.getElem?_set_self (by omega)]
    simp
  rw [formula_append]
  change (formulaSat (a.set l.index l.positive) pre &&
    (clauseSat (a.set l.index l.positive) c && formulaSat (a.set l.index l.positive) post))=true
  rw [pieces.1,pieces.2,yes]
  rfl

theorem private_clause_vanish {n : Nat} {p : Poly} {pre post : Formula} {c : Clause} {l : Literal}
    (fit : Fits n p) (hl : l.index<n) (mem : l∈c) (away : Avoids l.index (pre++post))
    (vanish : Vanishes n (pre++c::post) p) :
    Vanishes n (pre++post) (restrictPoly l.index l.positive p) := by
  intro a al sat
  rw [eval_restrict fit al hl]
  exact vanish _ (by simp [al]) (private_clause_set al hl mem away sat)

/-- A finite removal sequence in which each removed clause has a
private variable outside the prescribed monomial support. Formula
positions, rather than unverified external labels, determine the
clause that is removed. -/
inductive PeelOutside (n : Nat) (s : Bits) : Formula → Formula → Prop where
  | done (f : Formula) : PeelOutside n s f f
  | remove (pre post : Formula) (c : Clause) (l : Literal) (g : Formula) :
      l∈c → l.index<n → value s l.index=false →
      Avoids l.index (pre++post) → PeelOutside n s (pre++post) g →
      PeelOutside n s (pre++c::post) g

theorem peel_vanish {n : Nat} {s : Bits} {f g : Formula}
    (peel : PeelOutside n s f g) {p : Poly}
    (cap : degreeOK n (weight s) p=true) (h : Vanishes n f p) :
    ∃ q : Poly,degreeOK n (weight s) q=true ∧
      coefficient s q=coefficient s p ∧ Vanishes n g q := by
  induction peel generalizing p with
  | done f => exact ⟨p,cap,rfl,h⟩
  | remove pre post c l g ml hl absent away next ih =>
    let r := restrictPoly l.index l.positive p
    have rc : degreeOK n (weight s) r=true := restrict_cap cap _ _
    have eq : coefficient s r=coefficient s p :=
      restrict_top_coefficient absent (degreeOK_iff.mp cap).2 _
    have v : Vanishes n (pre++post) r :=
      private_clause_vanish (degreeOK_fits cap) hl ml away h
    obtain ⟨q,qc,qe,qv⟩ := ih rc v
    exact ⟨q,qc,qe.trans eq,qv⟩

theorem peel_to_empty_no_top {n : Nat} {s : Bits} {f : Formula} {p : Poly}
    (len : s.length=n) (peel : PeelOutside n s f [])
    (cap : degreeOK n (weight s) p=true) (v : Vanishes n f p) :
    odd (coefficient s p)=false := by
  obtain ⟨q,qc,eq,h⟩ := peel_vanish peel cap v
  have zero := odd_zero_coefficients (degreeOK_fits qc)
    (fun a al => h a al rfl) s len
  rw [←eq]
  exact zero

theorem peel_ideal {n : Nat} {s : Bits} {f g : Formula} {p : Poly}
    (peel : PeelOutside n s f g) (bf : BooleanPolynomial.Bounded n f)
    (bg : BooleanPolynomial.Bounded n g) (cap : degreeOK n (weight s) p=true)
    (h : Ideal n f p) :
    ∃ q : Poly,degreeOK n (weight s) q=true ∧ coefficient s q=coefficient s p ∧ Ideal n g q := by
  obtain ⟨q,qc,eq,v⟩ := peel_vanish peel cap (ideal_vanish bf h)
  exact ⟨q,qc,eq,vanish_ideal bg (degreeOK_fits qc) v⟩

theorem peel_empty_no_ideal_lead {n : Nat} {s : Bits} {f : Formula} {p : Poly}
    (len : s.length=n) (peel : PeelOutside n s f [])
    (bd : BooleanPolynomial.Bounded n f) (cap : degreeOK n (weight s) p=true)
    (h : Ideal n f p) : odd (coefficient s p)=false :=
  peel_to_empty_no_top len peel cap (ideal_vanish bd h)

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
