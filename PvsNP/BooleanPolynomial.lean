import PvsNP.SignedCover

/-! Executable polynomials in the Boolean quotient x_i^2=x_i.
A support is a fixed-length bit mask, and quotient multiplication
takes the union of supports. Coefficients are exact integers. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable (union)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)

abbrev Term := Bits × Int
abbrev Poly := List Term

def Fits (n : Nat) (p : Poly) : Prop := ∀ t∈p,t.1.length=n

def contained : Bits → Bits → Bool
  | [],[] => true
  | b::bs,a::as => (!b || a) && contained bs as
  | _,_ => false

def eval (a : Bits) : Poly → Int
  | [] => 0
  | t::ts => t.2*indicator (contained t.1 a)+eval a ts

theorem eval_append (a : Bits) (p q : Poly) :
    eval a (p++q)=eval a p+eval a q := by
  induction p with
  | nil => simp [eval]
  | cons t ts ih => simp only [List.cons_append,eval,ih]; omega

def constant (n : Nat) (k : Int) : Poly := [(List.replicate n false,k)]

def neg (p : Poly) : Poly := p.map fun t => (t.1,-t.2)

def sub (p q : Poly) : Poly := p++neg q

def mulTerm (t u : Term) : Term := (union t.1 u.1,t.2*u.2)

def mul (p q : Poly) : Poly := p.flatMap fun t => q.map (mulTerm t)

theorem contained_zero (a : Bits) : contained (List.replicate a.length false) a=true := by
  induction a with
  | nil => rfl
  | cons b bs ih => simp [contained,List.replicate_succ,ih]

theorem eval_constant (a : Bits) (k : Int) : eval a (constant a.length k)=k := by
  simp [constant,eval,contained_zero,indicator]

theorem eval_neg (a : Bits) (p : Poly) : eval a (neg p)= -(eval a p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change -t.2*indicator (contained t.1 a)+eval a (neg ts)=_
    rw [ih,eval,Int.neg_mul]
    omega

theorem eval_sub (a : Bits) (p q : Poly) : eval a (sub p q)=eval a p-eval a q := by
  rw [sub,eval_append,eval_neg]
  omega

theorem contained_union {s t a : Bits} (hs : s.length=a.length) (ht : t.length=a.length) :
    contained (union s t) a=(contained s a && contained t a) := by
  induction a generalizing s t with
  | nil => cases s <;> cases t <;> simp_all [contained,union]
  | cons b bs ih =>
    cases s with
    | nil => simp at hs
    | cons x xs =>
      cases t with
      | nil => simp at ht
      | cons y ys =>
        change ((!(x || y) || b) && contained (union xs ys) bs)=
          (((!x || b) && contained xs bs) && ((!y || b) && contained ys bs))
        rw [ih (by simpa using hs) (by simpa using ht)]
        cases x <;> cases y <;> cases b <;> simp

theorem eval_term_mul {a : Bits} {t : Term} {q : Poly} (ht : t.1.length=a.length)
    (hq : Fits a.length q) :
    eval a (q.map (mulTerm t))=t.2*indicator (contained t.1 a)*eval a q := by
  induction q with
  | nil => simp [eval]
  | cons u us ih =>
    have tail := ih (fun v hv => hq v (by simp [hv]))
    simp only [List.map_cons,eval,mulTerm,tail]
    rw [contained_union ht (hq u (by simp)),indicator_and,Int.mul_add]
    congr 1
    ac_rfl

theorem eval_mul {a : Bits} {p q : Poly} (hp : Fits a.length p) (hq : Fits a.length q) :
    eval a (mul p q)=eval a p*eval a q := by
  induction p with
  | nil => simp [mul,eval]
  | cons t ts ih =>
    have tail := ih (fun u hu => hp u (by simp [hu]))
    change eval a (q.map (mulTerm t)++mul ts q)=_
    rw [eval_append,eval_term_mul (hp t (by simp)) hq,tail,eval,Int.add_mul]

theorem fits_constant (n : Nat) (k : Int) : Fits n (constant n k) := by simp [Fits,constant]

theorem fits_neg {n : Nat} {p : Poly} (h : Fits n p) : Fits n (neg p) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact h u hu

theorem fits_sub {n : Nat} {p q : Poly} (hp : Fits n p) (hq : Fits n q) :
    Fits n (sub p q) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · exact fits_neg hq t h

theorem fits_mul {n : Nat} {p q : Poly} (hp : Fits n p) (hq : Fits n q) :
    Fits n (mul p q) := by
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  simp [mulTerm,union,hp u hu,hq v hv]

def variableMask : Nat → Nat → Bits
  | 0,_ => []
  | n+1,0 => true::List.replicate n false
  | n+1,i+1 => false::variableMask n i

def varPoly (n i : Nat) : Poly := [(variableMask n i,1)]

theorem variable_mask_length (n i : Nat) : (variableMask n i).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [variableMask,ih]

theorem variable_mask_eval (a : Bits) (i : Nat) (h : i<a.length) :
    contained (variableMask a.length i) a=a[i] := by
  induction a generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero => simp [variableMask,contained,contained_zero]
    | succ i =>
      have lt : i<bs.length := by simpa using h
      simp [variableMask,contained,ih i lt]

theorem eval_variable (a : Bits) (i : Nat) (h : i<a.length) :
    eval a (varPoly a.length i)=indicator a[i] := by
  simp [varPoly,eval,variable_mask_eval a i h]

theorem fits_variable (n i : Nat) : Fits n (varPoly n i) := by
  simp [Fits,varPoly,variable_mask_length]

end PvsNP.CNF.BooleanPolynomial
