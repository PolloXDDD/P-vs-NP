import PvsNP.BooleanDegreeBasis

/-! Evaluate a polynomial against arbitrary formal monomial values.
They need not be the products of a Boolean assignment. The
coefficient-normalization identity remains valid in this linear
functional, which is the basis of the relaxation. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Degree
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open Affine (dot addBits)
open ParityProjection (parity)

def odd (k : Int) : Bool := k%2==1

theorem odd_zero : odd 0=false := rfl
theorem odd_one : odd 1=true := rfl

theorem odd_add (x y : Int) : odd (x+y)=Bool.xor (odd x) (odd y) := by
  unfold odd
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rw [Int.add_emod]
  rcases hx with h|h <;> rcases hy with k|k <;> rw [h,k] <;> decide

theorem odd_mul (x y : Int) : odd (x*y)=(odd x && odd y) := by
  unfold odd
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rw [Int.mul_emod]
  rcases hx with h|h <;> rcases hy with k|k <;> rw [h,k] <;> decide

def linear (y : Bits → Bool) : Poly → Int
  | [] => 0
  | t::ts => t.2*indicator (y t.1)+linear y ts

theorem linear_eval (a : Bits) (p : Poly) : linear (fun s => contained s a) p=eval a p := by
  induction p with
  | nil => rfl
  | cons t ts ih => simp [linear,eval,ih]

theorem linear_append (y : Bits → Bool) (p q : Poly) :
    linear y (p++q)=linear y p+linear y q := by
  induction p with
  | nil => simp [linear]
  | cons t ts ih => simp only [List.cons_append,linear,ih]; omega

theorem linear_neg (y : Bits → Bool) (p : Poly) : linear y (neg p)= -(linear y p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change -t.2*indicator (y t.1)+linear y (neg ts)=_
    rw [ih,linear,Int.neg_mul]
    omega

theorem linear_sub (y : Bits → Bool) (p q : Poly) :
    linear y (sub p q)=linear y p-linear y q := by
  rw [sub,linear_append,linear_neg]
  omega

theorem linear_addTerm (y : Bits → Bool) (t : Term) (p : Poly) :
    linear y (addTerm t p)=t.2*indicator (y t.1)+linear y p := by
  induction p with
  | nil => simp [addTerm,linear]
  | cons u us ih =>
    unfold addTerm
    split
    next e => simp only [linear,Int.add_mul,e]; omega
    next => simp only [linear,ih]; omega

theorem linear_merge (y : Bits → Bool) (p : Poly) :
    linear y (merge p)=linear y p := by
  induction p with
  | nil => rfl
  | cons t ts ih => rw [merge,linear_addTerm,ih]; rfl

theorem linear_filter (y : Bits → Bool) (p : Poly) :
    linear y (p.filter fun t => t.2!=0)=linear y p := by
  induction p with
  | nil => rfl
  | cons t ts ih => by_cases z : t.2=0 <;> simp [linear,z,ih]

theorem linear_normalize (y : Bits → Bool) (p : Poly) :
    linear y (normalize p)=linear y p := by
  rw [normalize,linear_filter,linear_merge]

theorem linear_term_mul (y : Bits → Bool) (s : Bits) (k : Int) (p : Poly) :
    linear y (p.map (mulTerm (s,k)))=k*linear y (p.map (mulTerm (s,1))) := by
  induction p with
  | nil => simp [linear]
  | cons t ts ih =>
    simp only [List.map_cons,linear,mulTerm,Int.one_mul,ih,Int.mul_add]
    rw [Int.mul_assoc]

def coefficients (bs : List Bits) (p : Poly) : Bits :=
  bs.map fun s => odd (coefficient s p)

theorem dot_maps (bs : List Bits) (f g : Bits → Bool) :
    dot (bs.map f) (bs.map g)=parity (bs.map fun s => f s && g s) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [dot,parity,ih]

theorem unit_dot (bs : List Bits) (s : Bits) (b : Bool) (y : Bits → Bool)
    (nd : bs.Nodup) :
    dot (bs.map fun t => if t=s then b else false) (bs.map y)=
      (bs.contains s && b && y s) := by
  induction bs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    by_cases e : t=s
    · subst t
      have absent : ts.contains s=false := by simpa using no
      simp only [List.map_cons,dot,ite_true,ih tail]
      rw [absent]
      simp
    · have ne : s≠t := Ne.symm e
      simp only [List.map_cons,dot,e,ite_false,ih tail]
      simp [ne]

theorem coefficient_cons_odd (t : Term) (p : Poly) (s : Bits) :
    odd (coefficient s (t::p))=
      Bool.xor (if t.1=s then odd t.2 else false) (odd (coefficient s p)) := by
  rw [coefficient,odd_add]
  split <;> rfl

theorem coeffs_cons (bs : List Bits) (t : Term) (p : Poly) :
    coefficients bs (t::p)=
      addBits (bs.map fun s => if s=t.1 then odd t.2 else false) (coefficients bs p) := by
  induction bs with
  | nil => rfl
  | cons s ss ih =>
    simp only [coefficients,List.map_cons,addBits,List.cons.injEq]
    refine ⟨?_,ih⟩
    rw [coefficient_cons_odd]
    by_cases e : t.1=s
    · simp [e]
    · simp [e,show s≠t.1 from Ne.symm e]

theorem coeffs_linear (bs : List Bits) (p : Poly) (y : Bits → Bool)
    (nd : bs.Nodup) (covers : ∀ t∈p,t.1∈bs) :
    dot (coefficients bs p) (bs.map y)=odd (linear y p) := by
  induction p with
  | nil =>
    unfold coefficients
    rw [dot_maps]
    have eq : (bs.map fun s => odd (coefficient s []) && y s)=bs.map (fun _ => false) := by
      apply List.map_congr_left
      intro s _
      rfl
    rw [eq]
    exact ResolutionWidth.parity_false bs
  | cons t ts ih =>
    rw [coeffs_cons,Affine.dot_add,unit_dot bs t.1 (odd t.2) y nd,
      ih (fun u hu => covers u (by simp [hu]))]
    rw [linear,odd_add,odd_mul]
    have mem : bs.contains t.1=true := List.contains_iff_mem.mpr (covers t (by simp))
    rw [mem]
    cases y t.1 <;> simp [indicator,odd]

def decode : List Bits → Bits → Bits → Bool
  | s::ss,b::bs,t => if t=s then b else decode ss bs t
  | _,_,_ => false

theorem decode_roundtrip (bs : List Bits) (w : Bits) (nd : bs.Nodup)
    (len : w.length=bs.length) : bs.map (decode bs w)=w := by
  induction bs generalizing w with
  | nil => cases w <;> simp_all
  | cons s ss ih =>
    cases w with
    | nil => simp at len
    | cons b ws =>
      obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
      have eq : ss.map (decode (s::ss) (b::ws))=ss.map (decode ss ws) := by
        apply List.map_congr_left
        intro t ht
        have ne : t≠s := fun e => no (e ▸ ht)
        simp [decode,ne]
      rw [List.map_cons,eq,ih ws tail (by simpa using len)]
      simp [decode]

end PvsNP.CNF.BooleanPolynomial.Degree
