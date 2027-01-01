import PvsNP.BooleanPCSparseBarrier

/-! Stretching the ambient dimension adds unused zero coordinates;
shrinking sets deleted coordinates to zero. The map is a Boolean
quotient homomorphism and cannot expand the sparse monomial count. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (value)
open DecisionDiagram.Branching.CoverTable.Signed (indicator indicator_and)

def resizeMask : Nat → Bits → Bits
  | 0,_ => []
  | n+1,[] => false::resizeMask n []
  | n+1,b::bs => b::resizeMask n bs

theorem resize_mask_length (n : Nat) (s : Bits) : (resizeMask n s).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => cases s <;> simp [resizeMask,ih]

theorem resize_value (n : Nat) (s : Bits) (i : Nat) :
    value (resizeMask n s) i=(if i<n then value s i else false) := by
  induction n generalizing s i with
  | zero => simp [resizeMask,value]
  | succ n ih =>
    cases s with
    | nil =>
      cases i with
      | zero => simp [resizeMask,value]
      | succ i =>
        change value (resizeMask n []) i=(if i+1<n+1 then value [] (i+1) else false)
        rw [ih]
        simp [value]
    | cons b bs =>
      cases i with
      | zero => simp [resizeMask,value]
      | succ i =>
        change value (resizeMask n bs) i=(if i+1<n+1 then value bs i else false)
        rw [ih]
        simp
    
theorem resize_value_in {n i : Nat} (s : Bits) (hi : i<n) :
    value (resizeMask n s) i=value s i := by simp [resize_value,hi]

def retained (n : Nat) (s : Bits) : Bool := (s.drop n).all (! ·)

theorem contained_resize_zeros (s : Bits) :
    contained s (resizeMask s.length [])=s.all (! ·) := by
  induction s with
  | nil => rfl
  | cons b bs ih => simp [contained,resizeMask,ih]

theorem contained_resize_empty (a : Bits) :
    contained (resizeMask a.length []) a=true := by
  induction a with
  | nil => rfl
  | cons b bs ih => simp [contained,resizeMask,ih]

theorem contained_resize_exchange (s a : Bits) :
    contained s (resizeMask s.length a)=
      (retained a.length s && contained (resizeMask a.length s) a) := by
  induction s generalizing a with
  | nil => simp [contained,resizeMask,retained,contained_resize_empty]
  | cons b bs ih =>
    cases a with
    | nil => simp [contained_resize_zeros,retained,resizeMask,contained]
    | cons v vs =>
      simp only [List.length_cons,resizeMask,contained,ih,retained,List.drop_succ_cons]
      cases b <;> cases v <;> cases (bs.drop vs.length).all (! ·) <;>
        cases contained (resizeMask vs.length bs) vs <;> rfl

def resizeRaw (n : Nat) (p : Poly) : Poly :=
  (p.filter fun t => retained n t.1).map fun t => (resizeMask n t.1,t.2)

def resizePoly (n : Nat) (p : Poly) : Poly := reduce (resizeRaw n p)

theorem resize_raw_fit (n : Nat) (p : Poly) : Fits n (resizeRaw n p) := by
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  exact resize_mask_length n u.1

theorem resize_fit (n : Nat) (p : Poly) : Fits n (resizePoly n p) :=
  fits_reduce (resize_raw_fit n p)

theorem resize_eval_raw {m n : Nat} {p : Poly} {a : Bits} (fit : Fits m p)
    (al : a.length=n) : eval a (resizeRaw n p)=eval (resizeMask m a) p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have len := fit t (by simp)
    have tail := ih (fun u hu => fit u (by simp [hu]))
    have e := contained_resize_exchange t.1 a
    rw [len,al] at e
    unfold resizeRaw
    rw [List.filter_cons]
    cases keep : retained n t.1
    · simp only [Bool.false_eq_true,ite_false]
      change eval a (resizeRaw n ts)=_
      rw [tail,eval,e,keep]
      simp [indicator]
    · simp only [ite_true,List.map_cons,eval]
      change t.2*indicator (contained (resizeMask n t.1) a)+eval a (resizeRaw n ts)=_
      rw [tail,e,keep]
      simp

theorem resize_eval {m n : Nat} {p : Poly} {a : Bits} (fit : Fits m p)
    (al : a.length=n) :
    odd (eval a (resizePoly n p))=odd (eval (resizeMask m a) p) := by
  rw [resizePoly,odd_reduce,resize_eval_raw fit al]

theorem resize_equiv {m n : Nat} {p q : Poly} (pf : Fits m p) (qf : Fits m q)
    (eq : Equivalent m p q) : Equivalent n (resizePoly n p) (resizePoly n q) := by
  intro a al
  rw [resize_eval pf al,resize_eval qf al]
  exact eq _ (resize_mask_length _ _)

theorem resize_length_le (n : Nat) (p : Poly) : (resizePoly n p).length≤p.length := by
  let result := (resizePoly n p).map Prod.fst
  let source := (resizeRaw n p).map Prod.fst
  have nd : result.Nodup := by
    unfold result List.Nodup
    rw [List.pairwise_map]
    exact reduce_unique _
  have sub : result⊆source := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨u,hu,e⟩ := reduce_support_origin ht
    exact List.mem_map.mpr ⟨u,hu,e.symm⟩
  have le := nd.length_le_of_subset sub
  have raw : (resizeRaw n p).length≤p.length := by simp [resizeRaw,List.length_filter_le]
  exact Nat.le_trans (by simpa [result,source] using le) raw

theorem resize_constant (m n : Nat) :
    resizePoly n (constant m 1)=constant n 1 := by
  apply reduced_constant (resize_raw_fit _ _)
  intro a al
  rw [resize_eval_raw (fits_constant m 1) al]
  have len := resize_mask_length m a
  have h : eval (resizeMask m a) (constant m 1)=1 := by
    simpa only [len] using eval_constant (resizeMask m a) 1
  have h' : eval a (constant n 1)=1 := by simpa only [al] using eval_constant a 1
  rw [h,h']

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
