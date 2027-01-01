import PvsNP.BooleanClosureDual
import PvsNP.BooleanDegreeComplete

/-! At full degree, the saturated row space contains all monomial
multiples of the original clauses. The previous exact full-degree
linearization then implies completeness. The full basis has 2^n
coordinates, so this is not a polynomial-time result. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Affine (dot)
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open ParityProjection (value)

theorem fits_full {n : Nat} {p : Poly} (h : Fits n p) : degreeOK n n p=true :=
  degreeOK_iff.mpr ⟨h,fun t ht => by have w := weight_le t.1; rw [h t ht] at w; exact w⟩

theorem in_span_eval_equiv {n : Nat} {ps : List Poly} {p q : Poly}
    (hp : Fits n p) (hq : Fits n q) (e : Equivalent n p q)
    (h : InSpan n n ps p) : InSpan n n ps q :=
  (in_span_equiv hp hq e).mp h

theorem initial_in_span_full {n : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f)
    {c : Clause} (hc : c∈f) : InSpan n n (finalBasis n n f) (clauseFalse n c) := by
  have fin := final_spec (d := n) bd
  have inc : reduce (clauseFalse n c)∈initial n n f :=
    List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true (scope_bound (bd c hc))⟩,rfl⟩
  exact in_span_eval_equiv (fits_reduce (fits_clause_false _ _)) (fits_clause_false _ _)
    (reduce_equiv n _) (fin.2.2 _ inc)

def extendMask (n offset : Nat) (s : Bits) : Bits :=
  List.replicate offset false++s++List.replicate (n-(offset+s.length)) false

theorem extend_mask_length {n offset : Nat} {s : Bits} (h : offset+s.length≤n) :
    (extendMask n offset s).length=n := by simp [extendMask]; omega

theorem contained_false_prefix (k : Nat) (s a : Bits) (h : k≤a.length) :
    contained (List.replicate k false++s) a=contained s (a.drop k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | nil => simp at h
    | cons b bs =>
      simp [List.replicate_succ,contained,ih bs (by simpa using h : k≤bs.length)]

theorem contained_extend_step {n offset : Nat} {s a : Bits} (al : a.length=n)
    (h : offset+1+s.length≤n) (b : Bool) :
    contained (extendMask n offset (b::s)) a =
      ((!b || value a offset) && contained (extendMask n (offset+1) s) a) := by
  have le : offset<a.length := by omega
  have z : (a.drop offset).length>0 := by simp [List.length_drop]; omega
  cases e : a.drop offset with
  | nil => simp [e] at z
  | cons x xs =>
    have vx : value a offset=x := by
      have g := congrArg (fun r : Bits => r[0]?) e
      simp at g
      unfold value
      simpa using congrArg (fun r : Option Bool => r.getD false) g
    have tail : a.drop (offset+1)=xs := by
      rw [show offset+1=offset+1 from rfl,←List.drop_drop,e]
      rfl
    unfold extendMask
    rw [List.append_assoc,List.append_assoc,contained_false_prefix offset _ a (by omega),
      contained_false_prefix (offset+1) _ a (by omega),e,tail,vx]
    simp only [List.cons_append,contained,List.length_cons]
    have eq : offset+(s.length+1)=offset+1+s.length := by omega
    rw [eq]

/-- Multiplication by any fixed support is in the full-degree
closure, via a sequence of single-variable multiplications. -/
theorem monomial_span_aux {n : Nat} {ps : List Poly}
    (h : BasisOK n n ps) (fixed : round n n ps=ps)
    (offset : Nat) (s : Bits) (p : Poly) (fit : Fits n p)
    (mem : InSpan n n ps p) (bnd : offset+s.length≤n) :
    InSpan n n ps (mul p [(extendMask n offset s,1)]) := by
  induction s generalizing offset p with
  | nil =>
    have len := extend_mask_length bnd
    have mask : extendMask n offset []=List.replicate n false := by
      have rep (i j : Nat) : List.replicate i false++List.replicate j false=List.replicate (i+j) false := by
        induction i with
        | zero => simp
        | succ i ih => simp [List.replicate_succ,ih,show i+1+j=i+j+1 by omega]
      simp [extendMask,rep]
      omega
    have e : Equivalent n p (mul p [(extendMask n offset [],1)]) := by
      intro a al
      rw [eval_mul (al ▸ fit) (by simp [Fits,len,al]),mask,←al,eval,contained_zero]
      simp [indicator,eval]
    exact in_span_eval_equiv fit (fits_mul fit (by simp [Fits,len])) e mem
  | cons b s ih =>
    have bound : offset+1+s.length≤n := by simp at bnd; omega
    have off : offset<n := by omega
    have len := extend_mask_length bnd
    have len' := extend_mask_length bound
    cases b
    · have tail := ih (offset+1) p fit mem bound
      have e : Equivalent n (mul p [(extendMask n (offset+1) s,1)])
          (mul p [(extendMask n offset (false::s),1)]) := by
        intro a al
        subst n
        rw [eval_mul fit (by simp [Fits,len']),eval_mul fit (by simp [Fits,len])]
        simp only [eval,Int.one_mul,Int.add_zero,contained_extend_step rfl bound false,Bool.not_false,Bool.true_or,Bool.true_and]
      exact in_span_eval_equiv (fits_mul fit (by simp [Fits,len']))
        (fits_mul fit (by simp [Fits,len])) e tail
    · let l : Literal := ⟨offset,false⟩
      let p' := product n p l
      have f' : Fits n p' := fits_reduce (fits_mul fit (fits_literal _ _))
      have m' : InSpan n n ps p' := fixed_multiply h fixed off (fits_full fit) mem (fits_full f')
      have tail := ih (offset+1) p' f' m' bound
      have e : Equivalent n (mul p' [(extendMask n (offset+1) s,1)])
          (mul p [(extendMask n offset (true::s),1)]) := by
        intro a al
        subst n
        rw [eval_mul f' (by simp [Fits,len']),eval_mul fit (by simp [Fits,len]),odd_mul,odd_mul]
        unfold p' product
        rw [odd_reduce,eval_mul fit (fits_literal _ _),odd_mul,eval_literal_false a l off]
        simp only [eval,Int.one_mul,Int.add_zero,contained_extend_step rfl bound true]
        have ev : litSat a l= !(value a offset) := by
          simp [litSat,l,value]
        rw [ev]
        cases odd (eval a p) <;> cases value a offset <;>
          cases contained (extendMask a.length (offset+1) s) a <;> rfl
      exact in_span_eval_equiv (fits_mul f' (by simp [Fits,len']))
        (fits_mul fit (by simp [Fits,len])) e tail

theorem monomial_span {n : Nat} {ps : List Poly} {p : Poly} {s : Bits}
    (h : BasisOK n n ps) (fix : round n n ps=ps) (fit : Fits n p)
    (mem : InSpan n n ps p) (sl : s.length=n) :
    InSpan n n ps (mul p [(s,1)]) := by
  have e := monomial_span_aux h fix 0 s p fit mem (by simp [sl])
  simpa [extendMask,sl] using e

theorem static_multiple_in_span {n : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f)
    {c : Clause} (hc : c∈f) {s : Bits} (sl : s.length=n) :
    InSpan n n (finalBasis n n f) (multiple n c s) := by
  have fin := final_spec (d := n) bd
  have fit := fits_clause_false n c
  have sf : Fits n [(s,1)] := by simp [Fits,sl]
  have mem := monomial_span fin.1 fin.2.1 fit (initial_in_span_full bd hc) sl
  have e : Equivalent n (mul (clauseFalse n c) [(s,1)]) (multiple n c s) := by
    intro a al
    have fit' : Fits a.length (clauseFalse n c) := al ▸ fit
    have sf' : Fits a.length [(s,1)] := al ▸ sf
    rw [eval_mul fit' sf',multiple,eval_normalize,eval_mul sf' fit',Int.mul_comm]
  exact in_span_eval_equiv (fits_mul fit sf) (fits_multiple sl) e mem

theorem detect_full {n : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f) :
    detect n n f=true ↔ ¬ Satisfiable f := by
  constructor
  · exact detect_sound
  · intro no
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(Refutation.bounded_check_iff n f).mpr bd,?_⟩
    apply (member_exact (vectors_width n n (finalBasis n n f)) (coefficient_length _ _)).mpr
    apply Classical.byContradiction
    intro absent
    obtain ⟨a,al,zero,one⟩ := span_separate (vectors_width n n (finalBasis n n f))
      (coefficient_length (basis n n) (constant n 1)) absent
    have model : Affine.Model (system n n f) a := by
      intro r hr
      rcases List.mem_cons.mp hr with eq|hr
      · rw [eq]
        exact one
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
        obtain ⟨_,c,hc,s,hs,rfl⟩ := product_spec hp
        obtain ⟨w,_,e⟩ := static_multiple_in_span bd hc ((mem_basis n n s).mp hs).1
        change dot (coefficients (basis n n) (multiple n c s)) a=false
        rw [←e,sum_dot]
        have z : (vectors n n (finalBasis n n f)).map (fun r => dot r a)=
            List.replicate (vectors n n (finalBasis n n f)).length false :=
          List.map_eq_replicate_iff.mpr zero
        rw [z,Affine.Fourier.dot_right_zero]
    exact full_no_model bd no ⟨a,al,model⟩

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
