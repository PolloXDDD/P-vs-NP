import PvsNP.BooleanCalculusIdentity

/-! Every binary implication composition can be executed by polynomial
calculus at degree three, even when the parents are arbitrary reduced
representations of earlier derived implications. This local invariant is
independent of chain length. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus
open Degree
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def Represents (n : Nat) (p : Poly) (c : Clause) : Prop :=
  Fits n p ∧ Equivalent n p (clauseFalse n c)

theorem clause_degree {n d : Nat} {c : Clause}
    (bd : ∀ l∈c,l.index<n) (cap : c.length≤d) :
    degreeOK n d (clauseFalse n c)=true := by
  have scope : (InterfaceTable.clauseScope c).length≤c.length := by
    unfold InterfaceTable.clauseScope
    simpa using (PvsNP.CutRank.nodup_unique (c.map Literal.index)).length_le_of_subset (fun x hx => List.mem_eraseDups.mp hx)
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨len,w⟩ := (mem_basis n d t.1).mp (admitted_support bd (Nat.le_trans scope cap) t ht)
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len,decide_eq_true w⟩

theorem represents_reduce {n : Nat} {p : Poly} {c : Clause} (h : Represents n p c) :
    Represents n (reduce p) c :=
  ⟨fits_reduce h.1,fun a al => (odd_reduce a p).trans (h.2 a al)⟩

theorem mul_represents {n : Nat} {p : Poly} {c : Clause} {l : Literal}
    (h : Represents n p c) (bd : ∀ x∈c,x.index<n) (hl : l.index<n) :
    Represents n (mul p (literalFalse n l)) (c++[l]) := by
  refine ⟨fits_mul h.1 (fits_literal _ _),?_⟩
  intro a al
  subst n
  have b : ∀ x∈c++[l],x.index<a.length := by
    intro x hx
    rcases List.mem_append.mp hx with hc|hm
    · exact bd x hc
    · simpa using (show x=l from by simpa using hm) ▸ hl
  rw [eval_mul h.1 (fits_literal _ _),odd_mul,h.2 a rfl,
    eval_clause_false a c bd,eval_literal_false a l hl,eval_clause_false a _ b]
  simp only [clauseSat,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
  cases clauseSat a c <;> cases litSat a l <;> simp [indicator,odd_zero,odd_one]

theorem implication_bound {n : Nat} {x y : Literal}
    (hx : x.index<n) (hy : y.index<n) : ∀ l∈implication x y,l.index<n := by
  intro l hl
  simp [implication] at hl
  rcases hl with rfl|rfl <;> simp [opposite,hx,hy]

theorem appended_bound {n : Nat} {c : Clause} {l : Literal}
    (hc : ∀ x∈c,x.index<n) (hl : l.index<n) : ∀ x∈c++[l],x.index<n := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact hc x h
  · have e : x=l := by simpa using h
    simpa [e] using hl

theorem multiplication_cap {n : Nat} {p : Poly} {x y z : Literal}
    (hx : x.index<n) (hy : y.index<n) (hz : z.index<n)
    (hp : Represents n p (implication x y)) :
    degreeOK n 3 (reduce (mul p (literalFalse n z)))=true := by
  have b := appended_bound (implication_bound hx hy) hz
  have r := mul_represents hp (implication_bound hx hy) hz
  exact degree_of_equiv r.1 (fits_clause_false _ _) r.2
    (clause_degree b (by simp [implication]))

def product (n : Nat) (p : Poly) (l : Literal) : Poly := reduce (mul p (literalFalse n l))
def derived (n : Nat) (p q : Poly) (x z : Literal) : Poly :=
  reduce (product n p z ++ product n q (opposite x))

theorem derived_represents {n : Nat} {p q : Poly} {x y z : Literal}
    (hx : x.index<n) (hy : y.index<n) (hz : z.index<n)
    (hp : Represents n p (implication x y)) (hq : Represents n q (implication y z)) :
    Represents n (derived n p q x z) (implication x z) := by
  have pfit := fits_reduce (fits_mul hp.1 (fits_literal n z))
  have qfit := fits_reduce (fits_mul hq.1 (fits_literal n (opposite x)))
  refine ⟨fits_reduce (fun t ht => (List.mem_append.mp ht).elim (pfit t) (qfit t)),?_⟩
  intro a al
  subst n
  unfold derived product
  rw [odd_reduce,eval_append,odd_add,odd_reduce,odd_reduce,
    eval_mul hp.1 (fits_literal _ _),eval_mul hq.1 (fits_literal _ _),
    odd_mul,odd_mul,hp.2 a rfl,hq.2 a rfl]
  have v := compose_value a x y z hx hy hz
  have o := congrArg (fun v : Int => v==1) v
  change odd (eval a (reduce (mul (clauseFalse a.length (implication x y)) (literalFalse a.length z) ++
      mul (clauseFalse a.length (implication y z)) (literalFalse a.length (opposite x))))) =
      odd (eval a (clauseFalse a.length (implication x z))) at o
  rw [odd_reduce,eval_append,odd_add,eval_mul (fits_clause_false _ _) (fits_literal _ _),
    eval_mul (fits_clause_false _ _) (fits_literal _ _),odd_mul,odd_mul] at o
  exact o

theorem composition_caps {n : Nat} {p q : Poly} {x y z : Literal}
    (hx : x.index<n) (hy : y.index<n) (hz : z.index<n)
    (hp : Represents n p (implication x y)) (hq : Represents n q (implication y z)) :
    degreeOK n 3 (product n p z)=true ∧
    degreeOK n 3 (product n q (opposite x))=true ∧
    degreeOK n 2 (derived n p q x z)=true ∧
    Represents n (derived n p q x z) (implication x z) := by
  have ox : (opposite x).index<n := hx
  have r := derived_represents hx hy hz hp hq
  refine ⟨multiplication_cap hx hy hz hp,multiplication_cap hy hz ox hq,?_,r⟩
  unfold derived
  have pfit := fits_reduce (fits_mul hp.1 (fits_literal n z))
  have qfit := fits_reduce (fits_mul hq.1 (fits_literal n (opposite x)))
  have fit : Fits n (product n p z++product n q (opposite x)) := by
    intro t ht
    exact (List.mem_append.mp ht).elim (pfit t) (qfit t)
  have e : Equivalent n (product n p z++product n q (opposite x))
      (clauseFalse n (implication x z)) := fun a al =>
    (odd_reduce a _).symm.trans (r.2 a al)
  exact degree_of_equiv fit (fits_clause_false _ _) e
    (clause_degree (implication_bound hx hz) (by simp [implication]))

end PvsNP.CNF.BooleanPolynomial.Calculus
