import PvsNP.AffineFourierSupport

/-! Zero-mode contraction pairs equal frequencies. Any current
frequency outside the possible suffix support can be dropped
without altering the exact final scalar. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient)
open DecisionDiagram.Branching.CoverTable.Signed (total total_add total_mul total_congr)

def pairing : Poly → Poly → Int
  | [],_ => 0
  | t::ts,q => t.2*coefficient t.1 q+pairing ts q

theorem total_pairing {n : Nat} {p q : Poly}
    (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q) :
    total n (fun a => eval a p*eval a q)=(2:Int)^n*pairing p q := by
  induction p with
  | nil => simp [eval,total_const,pairing]
  | cons t ts ih =>
    have tail : BooleanPolynomial.Fits n ts := fun u hu => hp u (by simp [hu])
    have e : total n (fun a => eval a (t::ts)*eval a q)=
      total n (fun a => t.2*(chi t.1 a*eval a q)+eval a ts*eval a q) := by
      apply total_congr
      intro a _
      rw [eval,Int.add_mul,Int.mul_assoc]
    rw [e,total_add,total_mul,twisted_total (hp t (by simp)) hq,ih tail,pairing,Int.mul_add]
    congr 1
    ac_rfl

theorem zero_product {n : Nat} {p q : Poly}
    (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q) :
    coefficient (List.replicate n false) (mul p q)=pairing p q := by
  have e : total n (fun a => eval a (mul p q))=
      total n (fun a => eval a p*eval a q) := by
    apply total_congr
    intro a _
    exact eval_mul a p q
  rw [total_eval (fits_mul hp hq),total_pairing hp hq] at e
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (show (0:Int)<2 by decide))) e

def prune (keep : Bits → Bool) (p : Poly) : Poly := p.filter fun t => keep t.1

theorem prune_fits {n : Nat} {p : Poly} {keep : Bits → Bool}
    (hp : BooleanPolynomial.Fits n p) : BooleanPolynomial.Fits n (prune keep p) :=
  fun t ht => hp t (List.mem_filter.mp ht).1

theorem pairing_prune {p q : Poly} {keep : Bits → Bool}
    (hq : Supported (fun s => keep s=true) q) :
    pairing (prune keep p) q=pairing p q := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    cases e : keep t.1
    · have z : coefficient t.1 q=0 := by
        apply BooleanPolynomial.coefficient_absent
        intro u hu same
        have h := hq u hu
        rw [show u.1=t.1 from same,e] at h
        contradiction
      simp [prune,pairing,e,z] at ih ⊢
      exact ih
    · simp [prune,pairing,e] at ih ⊢
      rw [ih]

theorem zero_prune {n : Nat} {p q : Poly} {keep : Bits → Bool}
    (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q)
    (support : Supported (fun s => keep s=true) q) :
    coefficient (List.replicate n false) (mul (prune keep p) q)=
      coefficient (List.replicate n false) (mul p q) := by
  rw [zero_product (prune_fits hp) hq,zero_product hp hq,pairing_prune support]

end PvsNP.CNF.Affine.Fourier
