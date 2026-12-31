import PvsNP.AffineFourierCount

/-! Orthogonality identifies every coefficient, not only the zero
mode. Canonical spectral coefficients are unique and have a rigorous
bit bound after scaling, independently of the number of raw products. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Term Poly coefficient)
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_add total_mul total_congr)

theorem xor_zero_iff {n : Nat} {s t : Bits} (hs : s.length=n) (ht : t.length=n) :
    addBits s t=List.replicate n false ↔ s=t := by
  induction n generalizing s t with
  | zero =>
    have a : s=[] := List.length_eq_zero_iff.mp hs
    have b : t=[] := List.length_eq_zero_iff.mp ht
    simp [a,b,addBits]
  | succ n ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      cases t with
      | nil => simp at ht
      | cons c cs =>
        have h := ih (s:=bs) (t:=cs) (by simpa using hs) (by simpa using ht)
        simp only [addBits,List.replicate_succ,List.cons.injEq,h]
        cases b <;> cases c <;> simp

theorem inner_product {n : Nat} {s t : Bits} (hs : s.length=n) (ht : t.length=n) :
    total n (fun a => chi s a*chi t a)=if s=t then (2:Int)^n else 0 := by
  have len : (addBits s t).length=n := by rw [add_bits_length,hs,ht,Nat.max_self]
  have eq : (fun a => chi s a*chi t a)=chi (addBits s t) := by
    funext a
    exact (chi_add s t a).symm
  rw [eq,chi_total len]
  by_cases e : s=t
  · have z := (xor_zero_iff hs ht).mpr e
    rw [z,e]
    simp
  · have h : addBits s t≠List.replicate n false := fun z => e ((xor_zero_iff hs ht).mp z)
    simp [e,h]

theorem total_const (n : Nat) (c : Int) : total n (fun _ => c)=(2:Int)^n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,Int.pow_succ,Int.mul_assoc,Int.two_mul,Int.mul_add]

theorem twisted_total {n : Nat} {s : Bits} {p : Poly}
    (hs : s.length=n) (hp : BooleanPolynomial.Fits n p) :
    total n (fun a => chi s a*eval a p)=(2:Int)^n*coefficient s p := by
  induction p with
  | nil =>
    change total n (fun a => chi s a*0)=_
    simp [total_const,coefficient]
  | cons t ts ih =>
    have tail : BooleanPolynomial.Fits n ts := fun u hu => hp u (by simp [hu])
    have e : total n (fun a => chi s a*eval a (t::ts))=
      total n (fun a => t.2*(chi s a*chi t.1 a)+chi s a*eval a ts) := by
      apply total_congr
      intro a len
      rw [eval,Int.mul_add]
      congr 1
      ac_rfl
    rw [e,total_add,total_mul,inner_product hs (hp t (by simp)),ih tail]
    change t.2*(if s=t.1 then (2:Int)^n else 0)+(2:Int)^n*coefficient s ts=
      (2:Int)^n*((if t.1=s then t.2 else 0)+coefficient s ts)
    by_cases e : s=t.1
    · simp [e,Int.mul_add,Int.mul_comm]
    · simp [e,Ne.symm e]

theorem coefficient_ext {n : Nat} {s : Bits} {p q : Poly}
    (hs : s.length=n) (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q)
    (e : ∀ a : Bits,a.length=n → eval a p=eval a q) :
    coefficient s p=coefficient s q := by
  have eq : total n (fun a => chi s a*eval a p)=total n (fun a => chi s a*eval a q) := by
    apply total_congr
    intro a len
    rw [e a len]
  rw [twisted_total hs hp,twisted_total hs hq] at eq
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (show (0:Int)<2 by decide))) eq

theorem coefficient_interval {n : Nat} {rs : System} {f : FormCNF} {s : Bits}
    (hr : Bounded n rs) (hf : FormBounded n f) (hs : s.length=n) :
    let c := coefficient s (numerator n rs f)
    let b := (2:Int)^(rs.length+degree f)
    (-b ≤ c) ∧ c ≤ b := by
  let b := (2:Int)^(rs.length+degree f)
  let c := coefficient s (numerator n rs f)
  have bp : 0<b := Int.pow_pos (show (0:Int)<2 by decide)
  have np : (0:Int)<2^n := Int.pow_pos (show (0:Int)<2 by decide)
  have lo : total n (fun _ => -b)≤total n (fun a => chi s a*eval a (numerator n rs f)) := by
    apply Union.total_le
    intro a len
    rw [numerator_eval,chi]
    change -b≤phase (dot s a)*(b*indicator (systemTest rs a && testForms f a))
    cases dot s a <;> cases (systemTest rs a && testForms f a) <;> simp [phase,indicator] <;> omega
  have hi : total n (fun a => chi s a*eval a (numerator n rs f))≤total n (fun _ => b) := by
    apply Union.total_le
    intro a len
    rw [numerator_eval,chi]
    change phase (dot s a)*(b*indicator (systemTest rs a && testForms f a))≤b
    cases dot s a <;> cases (systemTest rs a && testForms f a) <;> simp [phase,indicator] <;> omega
  rw [total_const,twisted_total hs (numerator_fits hr hf)] at lo
  rw [total_const,twisted_total hs (numerator_fits hr hf)] at hi
  exact ⟨Int.le_of_mul_le_mul_left lo np,Int.le_of_mul_le_mul_left hi np⟩

theorem stored_interval {n : Nat} {rs : System} {f : FormCNF} {t : Term}
    (hr : Bounded n rs) (hf : FormBounded n f) (ht : t∈numerator n rs f) :
    -((2:Int)^(rs.length+degree f))≤t.2 ∧ t.2≤(2:Int)^(rs.length+degree f) := by
  have h := coefficient_interval hr hf (numerator_fits hr hf t ht)
  have unique : BooleanPolynomial.Unique (numerator n rs f) := BooleanPolynomial.normalize_unique _
  rw [BooleanPolynomial.coefficient_unique unique ht] at h
  exact h

end PvsNP.CNF.Affine.Fourier
