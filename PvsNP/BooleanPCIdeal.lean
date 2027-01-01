import PvsNP.BooleanPCRestriction

/-! Boolean quotient ideals admit a semantic characterization on
the finite Boolean cube. Here multipliers are unrestricted; this
does not assert a low-degree proof or a short ideal certificate. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def Vanishes (n : Nat) (f : Formula) (p : Poly) : Prop :=
  ∀ a : Bits,a.length=n → formulaSat a f=true → odd (eval a p)=false

def Ideal (n : Nat) (f : Formula) (p : Poly) : Prop :=
  ∃ hs : Refutation.Certificate,Refutation.WellFormed n f hs ∧
    Equivalent n p (Refutation.combine n f hs)

theorem eval_combine_mul {a : Bits} {p : Poly} {f : Formula} {hs : Refutation.Certificate}
    (hp : Fits a.length p) (wf : ∀ q∈hs,Fits a.length q) :
    eval a (Refutation.combine a.length f (hs.map (mul p)))=
      eval a p*eval a (Refutation.combine a.length f hs) := by
  induction f generalizing hs with
  | nil => simp [Refutation.combine,eval]
  | cons c cs ih =>
    cases hs with
    | nil => simp [Refutation.combine,eval]
    | cons q qs =>
      have qfit := wf q (by simp)
      simp only [List.map_cons,Refutation.combine,eval_append]
      rw [eval_mul (fits_mul hp qfit) (fits_clause_false _ _),
        eval_mul hp qfit,eval_mul qfit (fits_clause_false _ _),
        ih (fun q hq => wf q (by simp [hq])),Int.mul_add,Int.mul_assoc]

theorem ideal_vanish {n : Nat} {f : Formula} {p : Poly}
    (bd : BooleanPolynomial.Bounded n f) (h : Ideal n f p) : Vanishes n f p := by
  obtain ⟨hs,wf,eq⟩ := h
  intro a al sat
  rw [eq a al]
  subst n
  rw [Refutation.combine_sat a f hs wf.2 bd sat]
  rfl

theorem vanish_ideal {n : Nat} {f : Formula} {p : Poly}
    (bd : BooleanPolynomial.Bounded n f) (fit : Fits n p) (h : Vanishes n f p) :
    Ideal n f p := by
  let hs := Refutation.telescoping n f
  have wf := Refutation.telescoping_wf n f
  refine ⟨hs.map (mul p),⟨by simpa [hs] using wf.1,?_⟩,?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact fits_mul fit (wf.2 q hq)
  · intro a al
    subst n
    rw [eval_combine_mul fit wf.2,odd_mul]
    have tel := Refutation.telescoping_identity a f bd
    rw [eval_cnf a f bd] at tel
    cases sv : formulaSat a f
    · have one : eval a (Refutation.combine a.length f hs)=1 := by
        simpa [sv,indicator,hs] using tel
      rw [one,odd_one]
      cases odd (eval a p) <;> rfl
    · rw [h a rfl sv]
      rfl

theorem ideal_iff_vanish {n : Nat} {f : Formula} {p : Poly}
    (bd : BooleanPolynomial.Bounded n f) (fit : Fits n p) :
    Ideal n f p ↔ Vanishes n f p :=
  ⟨ideal_vanish bd,vanish_ideal bd fit⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
