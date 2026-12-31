import PvsNP.AffineFourierQuotientCount

/-! Rank-zero interfaces give exact independence of the two
Boolean predicates, even for overlapping syntactic variables.
This is a probability-product identity over the full cube. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier
open BooleanPolynomial (Poly coefficient)
open DecisionDiagram.Branching.CoverTable.Signed (indicator total total_congr total_mul)

theorem boundary_zero_word {n : Nat} {p q b : Space}
    (hp : p.Valid n) (hq : q.Valid n) (hb : b.Valid n)
    (eq : Equiv n b.basis (boundaryRows p q)) (dim : b.key.free=0)
    {s : Bits} (len : s.length=n)
    (h : impliedRow p (s,false)=true ∧ impliedRow q (s,false)=true) :
    s=List.replicate n false := by
  have zm : Model (boundaryRows p q) (List.replicate n false) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr <;>
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr <;> exact dot_right_zero _ _
  have m := (eq s len).mpr ((boundary_rows_exact hp hq).mpr h)
  obtain ⟨v,vl,vs⟩ := space_covers hb len m
  obtain ⟨w,wl,ws⟩ := space_covers hb (by simp : (List.replicate n false).length=n)
    ((eq _ (by simp)).mpr zm)
  have ev : v=[] := List.length_eq_zero_iff.mp (vl.trans dim)
  have ew : w=[] := List.length_eq_zero_iff.mp (wl.trans dim)
  rw [ev] at vs
  rw [ew] at ws
  exact vs.symm.trans ws

theorem independent_shared_mask {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (h : cutRank n [] f g=0)
    {s : Bits} (len : s.length=n)
    (hs : keep (suffixKernel n f) s=true) (ht : keep (suffixKernel n g) s=true) :
    s=List.replicate n false := by
  obtain ⟨p,ep,hp,_⟩ := suffix_exists hf
  obtain ⟨q,eq,hq,_⟩ := suffix_exists hg
  obtain ⟨b,eb,hb,be⟩ := boundary_exists hp hq
  have rank : cutRank n [] f g=b.key.free := by
    have same : prefixKernel n [] f=suffixKernel n f := rfl
    simp [cutRank,cutBoundary,same,ep,eq,eb]
  rw [rank] at h
  rw [ep] at hs
  rw [eq] at ht
  exact boundary_zero_word hp hq hb be h len ⟨hs,ht⟩

theorem pairing_only_zero (z : Bits) (p q : Poly)
    (h : ∀ t∈p,∀ u∈q,t.1=u.1 → t.1=z) :
    pairing p q=coefficient z p*coefficient z q := by
  induction p with
  | nil => simp [pairing,coefficient]
  | cons t ts ih =>
    have ht := ih (fun v hv u hu e => h v (by simp [hv]) u hu e)
    rw [pairing,ht]
    change t.2*coefficient t.1 q+coefficient z ts*coefficient z q=
      ((if t.1=z then t.2 else 0)+coefficient z ts)*coefficient z q
    by_cases e : t.1=z
    · simp [e,Int.add_mul]
    · have no : coefficient t.1 q=0 := by
        apply BooleanPolynomial.coefficient_absent
        intro u hu eq
        exact e (h t (by simp) u hu eq.symm)
      simp [e,no]

theorem independent_zero_product {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (h : cutRank n [] f g=0) :
    coefficient (List.replicate n false) (formulaProduct n (f++g))=
      coefficient (List.replicate n false) (formulaProduct n f)*
      coefficient (List.replicate n false) (formulaProduct n g) := by
  have eq : coefficient (List.replicate n false) (formulaProduct n (f++g))=
      coefficient (List.replicate n false) (mul (formulaProduct n f) (formulaProduct n g)) := by
    apply coefficient_ext (by simp) (formula_product_fits (bounded_cat hf hg))
      (fits_mul (formula_product_fits hf) (formula_product_fits hg))
    intro a _
    rw [eval_mul,formula_product_eval,formula_product_eval,formula_product_eval,
      degree_append,test_forms_append,Int.pow_add,DecisionDiagram.Branching.CoverTable.Signed.indicator_and]
    ac_rfl
  rw [eq,zero_product (formula_product_fits hf) (formula_product_fits hg)]
  apply pairing_only_zero
  intro t ht u hu e
  exact independent_shared_mask hf hg h (formula_product_fits hf t ht)
    (suffix_support hf t ht) (e.symm ▸ suffix_support hg u hu)

theorem formula_zero_count {n : Nat} {f : FormCNF} (hf : FormBounded n f) :
    (2:Int)^n*coefficient (List.replicate n false) (formulaProduct n f)=
      (2:Int)^degree f*Int.ofNat (countForms n [] f) := by
  rw [←total_eval (formula_product_fits hf)]
  have eq : total n (fun a => eval a (formulaProduct n f))=
      total n (fun a => (2:Int)^degree f*indicator (testForms f a)) :=
    total_congr n (fun a _ => formula_product_eval n f a)
  rw [eq,total_mul,total_filter_length,count_forms_exact (by intro r h; contradiction) hf]
  simp [accepted,systemTest]

/-- Exact factorization of counts under an independent cut. The
factor 2^n corrects for the shared assignment cube. -/
theorem independent_count_product {n : Nat} {f g : FormCNF}
    (hf : FormBounded n f) (hg : FormBounded n g) (h : cutRank n [] f g=0) :
    (2:Nat)^n*countForms n [] (f++g)=countForms n [] f*countForms n [] g := by
  let a : Int := 2^n
  let b : Int := 2^degree f
  let c : Int := 2^degree g
  let x : Int := coefficient (List.replicate n false) (formulaProduct n f)
  let y : Int := coefficient (List.replicate n false) (formulaProduct n g)
  let u : Int := Int.ofNat (countForms n [] f)
  let v : Int := Int.ofNat (countForms n [] g)
  let w : Int := Int.ofNat (countForms n [] (f++g))
  have ex : a*x=b*u := formula_zero_count hf
  have ey : a*y=c*v := formula_zero_count hg
  have ez : a*(x*y)=(b*c)*w := by
    have e := formula_zero_count (bounded_cat hf hg)
    rw [independent_zero_product hf hg h,degree_append,Int.pow_add] at e
    exact e
  have ee : (b*c)*(a*w)=(b*c)*(u*v) := calc
    _ = a*((b*c)*w) := by ac_rfl
    _ = a*(a*(x*y)) := by rw [ez]
    _ = (a*x)*(a*y) := by ac_rfl
    _ = (b*u)*(c*v) := by rw [ex,ey]
    _ = _ := by ac_rfl
  have nz : b*c≠0 := Int.ne_of_gt (Int.mul_pos (Int.pow_pos (by decide)) (Int.pow_pos (by decide)))
  have out := Int.eq_of_mul_eq_mul_left nz ee
  change (2:Int)^n*Int.ofNat (countForms n [] (f++g))=
      Int.ofNat (countForms n [] f)*Int.ofNat (countForms n [] g) at out
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_pow]
  exact out

end PvsNP.CNF.Affine.Fourier
