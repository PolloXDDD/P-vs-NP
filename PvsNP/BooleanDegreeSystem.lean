import PvsNP.BooleanDegreeLinear

/-! A degree-capped Boolean quotient linear system. Each variable
stands for the formal value of one square-free monomial. The
constant coordinate is one; every accepted monomial multiple of a
clause falsity polynomial is zero. Real SAT models lift into this
system, but arbitrary linear solutions need not be real models. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Degree
open Affine (Row System Model Holds dot)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open ParityProjection (value)

def multiple (n : Nat) (c : Clause) (s : Bits) : Poly :=
  normalize (mul [(s,1)] (clauseFalse n c))

theorem fits_multiple {n : Nat} {c : Clause} {s : Bits} (h : s.length=n) :
    Fits n (multiple n c s) :=
  fits_normalize (fits_mul (by simp [Fits,h]) (fits_clause_false n c))

def covered (bs : List Bits) (p : Poly) : Bool := p.all fun t => bs.contains t.1

theorem covered_iff (bs : List Bits) (p : Poly) :
    covered bs p=true ↔ ∀ t∈p,t.1∈bs := by
  simp [covered,List.all_eq_true]

/-- Skip a wide clause before polynomial expansion. All nonzero
rows retained below are checked against the actual basis. -/
def clauseProducts (n d : Nat) (bs : List Bits) (c : Clause) : List Poly :=
  if (InterfaceTable.clauseScope c).length≤d then
    (bs.map (multiple n c)).filter (covered bs)
  else []

def products (n d : Nat) (bs : List Bits) (f : Formula) : List Poly :=
  f.flatMap (clauseProducts n d bs)

def system (n d : Nat) (f : Formula) : System :=
  let bs := basis n d
  (coefficients bs (constant n 1),true)::(products n d bs f).map fun p => (coefficients bs p,false)

theorem system_bounded (n d : Nat) (f : Formula) :
    Affine.Bounded (basis n d).length (system n d f) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hm
  · simp [coefficients]
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
    simp [coefficients]

theorem product_spec {n d : Nat} {bs : List Bits} {f : Formula} {p : Poly}
    (h : p∈products n d bs f) :
    (∀ t∈p,t.1∈bs) ∧ ∃ c∈f,∃ s∈bs,p=multiple n c s := by
  obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp h
  unfold clauseProducts at hm
  split at hm
  · obtain ⟨h1,h2⟩ := List.mem_filter.mp hm
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp h1
    exact ⟨(covered_iff bs p).mp h2,c,hc,s,hs,eq.symm⟩
  · contradiction

theorem multiple_zero {n : Nat} {c : Clause} {s a : Bits} (sl : s.length=n) (al : a.length=n)
    (b : ∀ l∈c,l.index<n) (yes : clauseSat a c=true) : eval a (multiple n c s)=0 := by
  rw [←al] at sl b
  rw [←al,multiple,eval_normalize,eval_mul (by simp [Fits,sl]) (fits_clause_false _ _),
    eval_clause_false a c b,yes]
  simp [indicator]

theorem model_lift {n d : Nat} {f : Formula} {a : Bits}
    (al : a.length=n) (bd : Bounded n f) (sat : formulaSat a f=true) :
    Model (system n d f) ((basis n d).map fun s => contained s a) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hm
  · have cov : ∀ t∈constant n 1,t.1∈basis n d := by
      simp [constant,zero_mem]
    unfold Holds
    rw [coeffs_linear _ _ _ (basis_nodup n d) cov,linear_eval,←al,eval_constant]
    rfl
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨cov,c,hc,s,hs,rfl⟩ := product_spec hp
    have zero := multiple_zero ((mem_basis n d s).mp hs).1 al (bd c hc)
      (List.all_eq_true.mp sat c hc)
    unfold Holds
    rw [coeffs_linear _ _ _ (basis_nodup n d) cov,linear_eval,zero]
    rfl

/-- Acceptance means that the explicitly constructed monomial
matrix has no model, which implies no Boolean model of the CNF. -/
def verify (n d : Nat) (f : Formula) (mask : Bits) : Bool :=
  Refutation.boundedCheck n f && Affine.Dual.verify (basis n d).length (system n d f) mask

def generate (n d : Nat) (f : Formula) : Option Bits :=
  if Refutation.boundedCheck n f then
    Affine.Dual.generate (basis n d).length (system n d f)
  else none

theorem verify_sound {n d : Nat} {f : Formula} {mask : Bits} (h : verify n d f mask=true) :
    ¬ Satisfiable f := by
  obtain ⟨bd,ok⟩ := Bool.and_eq_true_iff.mp h
  have b := (Refutation.bounded_check_iff n f).mp bd
  rintro sat
  obtain ⟨a,len,yes⟩ := (bounded_sat b).mp sat
  exact Affine.Dual.verify_sound (system_bounded n d f) ok _ (model_lift len b yes)

theorem generated_verified {n d : Nat} {f : Formula} {mask : Bits}
    (h : generate n d f=some mask) : verify n d f mask=true := by
  unfold generate at h
  split at h
  next bd =>
    exact Bool.and_eq_true_iff.mpr ⟨bd,Affine.Dual.generated_verified (system_bounded n d f) h⟩
  next => contradiction

theorem generated_sound {n d : Nat} {f : Formula} {mask : Bits}
    (h : generate n d f=some mask) : ¬ Satisfiable f :=
  verify_sound (generated_verified h)

theorem scope_bound {n : Nat} {c : Clause} (h : ∀ l∈c,l.index<n) :
    (InterfaceTable.clauseScope c).length≤n := by
  have nd := PvsNP.CutRank.nodup_unique (c.map Literal.index)
  have inc : InterfaceTable.clauseScope c⊆List.range n := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hi)
    exact List.mem_range.mpr (h l hl)
  simpa [InterfaceTable.clauseScope] using nd.length_le_of_subset inc

theorem full_product {n : Nat} {f : Formula} {c : Clause} {s : Bits}
    (b : Bounded n f) (hc : c∈f) (sl : s.length=n) :
    multiple n c s∈products n n (basis n n) f := by
  apply List.mem_flatMap.mpr
  refine ⟨c,hc,?_⟩
  simp only [clauseProducts,scope_bound (b c hc),ite_true]
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨s,full_basis n s sl,rfl⟩,(covered_iff _ _).mpr ?_⟩
  exact fun t ht => full_basis _ _ (fits_multiple sl t ht)

theorem coefficient_length (bs : List Bits) (p : Poly) : (coefficients bs p).length=bs.length :=
  List.length_map ..

theorem products_count (n d : Nat) (bs : List Bits) (f : Formula) :
    (products n d bs f).length≤f.length*bs.length := by
  induction f with
  | nil => simp [products]
  | cons c cs ih =>
    have hc : (clauseProducts n d bs c).length≤bs.length := by
      unfold clauseProducts
      split
      · simpa using List.length_filter_le (covered bs) (bs.map (multiple n c))
      · simp
    simp only [products,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem system_rows (n d : Nat) (f : Formula) :
    (system n d f).length≤1+f.length*(n+1)^d := by
  have h := Nat.le_trans (products_count n d (basis n d) f)
    (Nat.mul_le_mul_left f.length (basis_count n d))
  simp [system]
  omega

end PvsNP.CNF.BooleanPolynomial.Degree
