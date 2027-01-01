import PvsNP.BooleanClosureImage

/-! Interpret the finite matrix calculation as polynomial calculus.
All products are computed in the square-free quotient. The high
coordinates are precisely supports of degree d+1. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Affine (addBits)
open DecisionDiagram.Branching.CoverTable (union)

def combo : Bits → List Poly → Poly
  | b::bs,p::ps => if b then p++combo bs ps else combo bs ps
  | _,_ => []

theorem combo_fits {n : Nat} {ps : List Poly} (h : ∀ p∈ps,Fits n p) (w : Bits) :
    Fits n (combo w ps) := by
  induction w generalizing ps with
  | nil => simp [combo,Fits]
  | cons b bs ih =>
    cases ps with
    | nil => simp [combo,Fits]
    | cons p ps =>
      have tail := ih (ps := ps) (fun u hu => h u (by simp [hu]))
      cases b
      · exact tail
      · intro t ht
        exact (List.mem_append.mp ht).elim (h p (by simp) t) (tail t)

theorem coeff_nil (bs : List Bits) : coefficients bs []=List.replicate bs.length false := by
  induction bs with
  | nil => rfl
  | cons s ss ih => simp [coefficients,coefficient,odd_zero,List.replicate_succ,←ih]

theorem coeff_append (bs : List Bits) (p q : Poly) :
    coefficients bs (p++q)=addBits (coefficients bs p) (coefficients bs q) := by
  induction bs with
  | nil => rfl
  | cons s ss ih =>
    simp [coefficients,coefficient_append,odd_add,addBits]
    simpa [coefficients,coefficient_append,odd_add] using ih

theorem combo_coefficients (bs : List Bits) (ps : List Poly) (w : Bits) :
    coefficients bs (combo w ps)=sum bs.length w (ps.map (coefficients bs)) := by
  induction w generalizing ps with
  | nil => simp [combo,sum,coeff_nil]
  | cons b ws ih =>
    cases ps with
    | nil => simp [combo,sum,coeff_nil]
    | cons p ps => cases b <;> simp [combo,sum,coeff_append,ih]

theorem mul_append (p q r : Poly) : mul (p++q) r=mul p r++mul q r := by
  simp [mul,List.flatMap_append]

theorem mul_combo (ps : List Poly) (w : Bits) (r : Poly) :
    mul (combo w ps) r=combo w (ps.map fun p => mul p r) := by
  induction w generalizing ps with
  | nil => rfl
  | cons b bs ih =>
    cases ps with
    | nil => rfl
    | cons p ps => cases b <;> simp [combo,mul_append,ih]

theorem combo_zero {ps : List Poly} {w a : Bits}
    (h : ∀ p∈ps,odd (eval a p)=false) : odd (eval a (combo w ps))=false := by
  induction w generalizing ps with
  | nil => rfl
  | cons b bs ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have tail := ih (ps := ps) (fun p hp => h p (by simp [hp]))
      cases b
      · exact tail
      · change odd (eval a (p++combo bs ps))=false
        rw [eval_append,odd_add,h p (by simp),tail]
        rfl

theorem reduce_coefficients {n : Nat} {bs : List Bits} {p : Poly}
    (hb : ∀ s∈bs,s.length=n) (hp : Fits n p) :
    coefficients bs (reduce p)=coefficients bs p := by
  unfold coefficients
  apply List.map_congr_left
  intro s hs
  exact equivalent_coeff (fits_reduce hp) hp (reduce_equiv n p) s (hb s hs)

theorem weight_union (s t : Bits) : weight (union s t)≤weight s+weight t := by
  induction s generalizing t with
  | nil => cases t <;> simp [union,weight]
  | cons b bs ih =>
    cases t with
    | nil => simp [union,weight]
    | cons c cs =>
      have a := ih cs
      change weight ((b || c)::union bs cs)≤weight (b::bs)+weight (c::cs)
      cases b <;> cases c <;> simp only [weight,Bool.false_or,Bool.true_or,ite_true] <;> omega

theorem variable_weight (n i : Nat) : weight (variableMask n i)≤1 := by
  induction n generalizing i with
  | zero => simp [variableMask,weight]
  | succ n ih =>
    cases i with
    | zero => simp [variableMask,weight,weight_zero]
    | succ i => simpa [variableMask,weight] using ih i

theorem literal_weight (n : Nat) (l : Literal) :
    ∀ t∈literalFalse n l,weight t.1≤1 := by
  intro t ht
  unfold literalFalse at ht
  split at ht
  · rcases List.mem_append.mp ht with hc|hc
    · have eq : t=(List.replicate n false,1) := by simpa [constant] using hc
      simp [eq,weight_zero]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
      have eq : u=(variableMask n l.index,1) := by simpa [varPoly] using hu
      exact (by simpa [eq] using variable_weight n l.index)
  · have eq : t=(variableMask n l.index,1) := by simpa [varPoly] using ht
    simpa [eq] using variable_weight n l.index

theorem degreeOK_iff {n d : Nat} {p : Poly} :
    degreeOK n d p=true ↔ Fits n p ∧ ∀ t∈p,weight t.1≤d := by
  constructor
  · intro h
    exact ⟨degreeOK_fits h,fun t ht => of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t ht)).2⟩
  · rintro ⟨h,w⟩
    apply List.all_eq_true.mpr
    intro t ht
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (h t ht),decide_eq_true (w t ht)⟩

theorem combo_degree {n d : Nat} {ps : List Poly}
    (h : ∀ p∈ps,degreeOK n d p=true) (w : Bits) :
    degreeOK n d (combo w ps)=true := by
  induction w generalizing ps with
  | nil => rfl
  | cons b bs ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have tail := ih (ps := ps) (fun p hp => h p (by simp [hp]))
      cases b
      · exact tail
      · change degreeOK n d (p++combo bs ps)=true
        change (p++combo bs ps).all (fun t => t.1.length==n && weight t.1≤d)=true
        rw [List.all_append]
        exact Bool.and_eq_true_iff.mpr ⟨h p (by simp),tail⟩

theorem product_degree {n d : Nat} {p : Poly} (h : degreeOK n d p=true) (l : Literal) :
    degreeOK n (d+1) (mul p (literalFalse n l))=true := by
  obtain ⟨fit,cap⟩ := degreeOK_iff.mp h
  apply degreeOK_iff.mpr
  refine ⟨fits_mul fit (fits_literal n l),?_⟩
  intro t ht
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  have e := weight_union u.1 v.1
  have a := cap u hu
  have b := literal_weight n l v hv
  change weight (union u.1 v.1)≤d+1
  omega

def highBasis (n d : Nat) : List Bits := (basis n (d+1)).filter fun s => d<weight s

theorem high_basis_mem (n d : Nat) (s : Bits) :
    s∈highBasis n d ↔ s.length=n ∧ weight s=d+1 := by
  rw [highBasis,List.mem_filter,mem_basis]
  simp only [decide_eq_true_eq]
  omega

theorem high_len (n d : Nat) : ∀ s∈highBasis n d,s.length=n :=
  fun s hs => ((high_basis_mem n d s).mp hs).1

theorem low_len (n d : Nat) : ∀ s∈basis n d,s.length=n :=
  fun s hs => ((mem_basis n d s).mp hs).1

theorem high_zero_iff {n d : Nat} {p : Poly} (h : degreeOK n (d+1) p=true) :
    coefficients (highBasis n d) p=List.replicate (highBasis n d).length false ↔
      degreeOK n d (reduce p)=true := by
  have fit := degreeOK_fits h
  have eq := reduce_coefficients (high_len n d) fit
  rw [←eq]
  constructor
  · intro z
    have z' := List.map_eq_replicate_iff.mp z
    apply degreeOK_iff.mpr
    refine ⟨fits_reduce fit,?_⟩
    intro t ht
    by_cases cap : weight t.1≤d
    · exact cap
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      obtain ⟨v,hv,key⟩ := merge_key (List.mem_filter.mp hu).1
      have bound := (degreeOK_iff.mp h).2 v hv
      have mem : u.1∈highBasis n d := by
        apply (high_basis_mem n d u.1).mpr
        rw [key]
        have cap' : ¬weight u.1≤d := cap
        rw [key] at cap'
        exact ⟨fit v hv,by omega⟩
      have c := z' u.1 mem
      have tmem : (u.1,1)∈reduce p := List.mem_map.mpr ⟨u,hu,rfl⟩
      rw [coefficient_unique (reduce_unique p) tmem,odd_one] at c
      contradiction
  · intro yes
    apply List.map_eq_replicate_iff.mpr
    intro s hs
    have deg := ((high_basis_mem n d s).mp hs).2
    have no : ∀ t∈reduce p,t.1≠s := by
      intro t ht eq
      have bound := (degreeOK_iff.mp yes).2 t ht
      rw [eq,deg] at bound
      omega
    rw [coefficient_absent no,odd_zero]

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
