import PvsNP.AffineHub
import PvsNP.BooleanNormal

/-! Sparse Walsh characters provide a different exact algebra:
multiplication is XOR convolution rather than intersections of
affine spaces. Reuse the coefficient-map normalizer, but prove
evaluation in the character basis independently. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Term Poly normalize coefficient constant neg sub)
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_add total_mul total_congr)

def phase (b : Bool) : Int := if b then -1 else 1
def chi (mask a : Bits) : Int := phase (dot mask a)

theorem phase_xor (b c : Bool) : phase (Bool.xor b c)=phase b*phase c := by
  cases b <;> cases c <;> decide

theorem chi_add (s t a : Bits) : chi (addBits s t) a=chi s a*chi t a := by
  simp only [chi,dot_add,phase_xor]

theorem chi_zero (n : Nat) (a : Bits) : chi (List.replicate n false) a=1 := by
  simp [chi,zero_replicate_dot,phase]

def eval (a : Bits) : Poly → Int
  | [] => 0
  | t::ts => t.2*chi t.1 a+eval a ts

theorem eval_append (a : Bits) (p q : Poly) :
    eval a (p++q)=eval a p+eval a q := by
  induction p with
  | nil => simp [eval]
  | cons t ts ih => simp only [List.cons_append,eval,ih]; omega

theorem eval_constant (n : Nat) (a : Bits) (c : Int) :
    eval a (constant n c)=c := by
  simp [constant,eval,chi_zero]

theorem eval_neg (a : Bits) (p : Poly) : eval a (neg p)= -eval a p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change -t.2*chi t.1 a+eval a (neg ts)=_
    rw [ih,eval,Int.neg_mul]
    omega

theorem eval_sub (a : Bits) (p q : Poly) : eval a (sub p q)=eval a p-eval a q := by
  rw [sub,eval_append,eval_neg]
  omega

theorem eval_addTerm (a : Bits) (t : Term) (p : Poly) :
    eval a (BooleanPolynomial.addTerm t p)=eval a [t]+eval a p := by
  induction p with
  | nil => simp [BooleanPolynomial.addTerm,eval]
  | cons u us ih =>
    unfold BooleanPolynomial.addTerm
    split
    next e => simp only [eval,Int.add_mul,e]; omega
    next ne => simp only [eval] at ih ⊢; omega

theorem eval_merge (a : Bits) (p : Poly) :
    eval a (BooleanPolynomial.merge p)=eval a p := by
  induction p with
  | nil => rfl
  | cons t ts ih => rw [BooleanPolynomial.merge,eval_addTerm,ih]; simp [eval]

theorem eval_filter (a : Bits) (p : Poly) :
    eval a (p.filter fun t => t.2!=0)=eval a p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    by_cases z : t.2=0 <;> simp [eval,ih,z]

theorem eval_normalize (a : Bits) (p : Poly) : eval a (normalize p)=eval a p := by
  rw [normalize,eval_filter,eval_merge]

def mulTerm (t u : Term) : Term := (addBits t.1 u.1,t.2*u.2)
def rawMul (p q : Poly) : Poly := p.flatMap fun t => q.map (mulTerm t)
def mul (p q : Poly) : Poly := normalize (rawMul p q)

theorem eval_term_mul (a : Bits) (t : Term) (q : Poly) :
    eval a (q.map (mulTerm t))=t.2*chi t.1 a*eval a q := by
  induction q with
  | nil => simp [eval]
  | cons u us ih =>
    simp only [List.map_cons,eval,mulTerm,ih,chi_add,Int.mul_add]
    congr 1
    ac_rfl

theorem eval_raw_mul (a : Bits) (p q : Poly) : eval a (rawMul p q)=eval a p*eval a q := by
  induction p with
  | nil => simp [rawMul,eval]
  | cons t ts ih =>
    change eval a (q.map (mulTerm t)++rawMul ts q)=_
    rw [eval_append,eval_term_mul,ih,eval,Int.add_mul]

theorem eval_mul (a : Bits) (p q : Poly) : eval a (mul p q)=eval a p*eval a q := by
  rw [mul,eval_normalize,eval_raw_mul]

theorem fits_mul {n : Nat} {p q : Poly} (hp : BooleanPolynomial.Fits n p) (hq : BooleanPolynomial.Fits n q) :
    BooleanPolynomial.Fits n (mul p q) := by
  apply BooleanPolynomial.fits_normalize
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  change (addBits u.1 v.1).length=n
  rw [add_bits_length,hp u hu,hq v hv,Nat.max_self]

/-- The sum of a character over a complete Boolean cube vanishes
unless its mask is the all-zero vector. -/
theorem chi_total {n : Nat} {s : Bits} (hs : s.length=n) :
    total n (chi s)=if s=List.replicate n false then (2:Int)^n else 0 := by
  induction n generalizing s with
  | zero =>
    have z : s=[] := List.length_eq_zero_iff.mp hs
    subst s
    rfl
  | succ n ih =>
    cases s with
    | nil => simp at hs
    | cons b bs =>
      have len : bs.length=n := by simpa using hs
      have hf : (fun a => chi (b::bs) (false::a))=fun a => chi bs a := by
        funext a
        simp [chi,dot,phase]
      have ht : (fun a => chi (b::bs) (true::a))=fun a => phase b*chi bs a := by
        funext a
        simp [chi,dot,phase_xor]
      rw [total,hf,ht,total_mul,ih len]
      cases b
      · simp only [phase,List.replicate_succ,List.cons.injEq,true_and]
        split <;> simp [Int.pow_succ] <;> omega
      · simp [phase,List.replicate_succ]
        omega

theorem total_eval {n : Nat} {p : Poly} (hp : BooleanPolynomial.Fits n p) :
    total n (fun a => eval a p)=(2:Int)^n*coefficient (List.replicate n false) p := by
  induction p with
  | nil =>
    change total n (fun _ => 0)=_
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := ih (by intro t h; contradiction)
      change total n (fun _ => 0)=0 at e
      change total n (fun _ => 0)+total n (fun _ => 0)=0
      rw [e]
      rfl
  | cons t ts ih =>
    have tail : BooleanPolynomial.Fits n ts := fun u hu => hp u (by simp [hu])
    change total n (fun a => t.2*chi t.1 a+eval a ts)=_
    rw [total_add,total_mul,chi_total (hp t (by simp)),ih tail]
    change t.2*(if t.1=List.replicate n false then (2:Int)^n else 0)+
      (2:Int)^n*coefficient (List.replicate n false) ts=
      (2:Int)^n*((if t.1=List.replicate n false then t.2 else 0)+coefficient (List.replicate n false) ts)
    split <;> simp_all [Int.mul_add,Int.mul_comm]

end PvsNP.CNF.Affine.Fourier
