import PvsNP.BooleanPolynomial

/-! Coefficient consolidation and uniqueness of the square-free
representation. The Boolean evaluation map is injective on normal forms. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def coefficient (s : Bits) : Poly → Int
  | [] => 0
  | t::ts => (if t.1=s then t.2 else 0)+coefficient s ts

def addTerm (t : Term) : Poly → Poly
  | [] => [t]
  | u::us => if u.1=t.1 then (u.1,u.2+t.2)::us else u::addTerm t us

def merge : Poly → Poly
  | [] => []
  | t::ts => addTerm t (merge ts)

def normalize (p : Poly) : Poly := (merge p).filter fun t => t.2!=0

theorem eval_addTerm (a : Bits) (t : Term) (p : Poly) :
    eval a (addTerm t p)=eval a [t]+eval a p := by
  induction p with
  | nil => simp [addTerm,eval]
  | cons u us ih =>
    unfold addTerm
    split
    next e => simp only [eval,Int.add_mul,e]; omega
    next ne => simp only [eval] at ih ⊢; omega

theorem eval_merge (a : Bits) (p : Poly) : eval a (merge p)=eval a p := by
  induction p with
  | nil => rfl
  | cons t ts ih => rw [merge,eval_addTerm,ih]; simp [eval]

theorem eval_filter (a : Bits) (p : Poly) :
    eval a (p.filter fun t => t.2!=0)=eval a p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    by_cases z : t.2=0 <;> simp [eval,ih,z]

theorem eval_normalize (a : Bits) (p : Poly) : eval a (normalize p)=eval a p := by
  rw [normalize,eval_filter,eval_merge]

theorem addTerm_key {t u : Term} {p : Poly} (h : u∈addTerm t p) :
    u.1=t.1 ∨ ∃ v∈p,u.1=v.1 := by
  induction p with
  | nil =>
    simp [addTerm] at h
    exact Or.inl (congrArg Prod.fst h)
  | cons v vs ih =>
    unfold addTerm at h
    split at h
    next e =>
      rcases List.mem_cons.mp h with eq | hm
      · exact Or.inl ((congrArg Prod.fst eq).trans e)
      · exact Or.inr ⟨u,by simp [hm],rfl⟩
    next ne =>
      rcases List.mem_cons.mp h with eq | hm
      · exact Or.inr ⟨v,by simp,congrArg Prod.fst eq⟩
      · rcases ih hm with eq | ⟨x,hx,eq⟩
        · exact Or.inl eq
        · exact Or.inr ⟨x,by simp [hx],eq⟩

theorem merge_key {u : Term} {p : Poly} (h : u∈merge p) :
    ∃ t∈p,u.1=t.1 := by
  induction p generalizing u with
  | nil => contradiction
  | cons t ts ih =>
    rcases addTerm_key h with eq | ⟨v,hv,eq⟩
    · exact ⟨t,by simp,eq⟩
    · obtain ⟨x,hx,e⟩ := ih hv
      exact ⟨x,by simp [hx],eq.trans e⟩

theorem fits_normalize {n : Nat} {p : Poly} (h : Fits n p) : Fits n (normalize p) := by
  intro t ht
  obtain ⟨u,hu,e⟩ := merge_key (List.mem_filter.mp ht).1
  rw [e,h u hu]

def Unique (p : Poly) : Prop := p.Pairwise fun t u => t.1≠u.1

theorem addTerm_unique {p : Poly} (h : Unique p) (t : Term) : Unique (addTerm t p) := by
  induction p with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    unfold addTerm
    split
    · exact List.pairwise_cons.mpr ⟨head,tail⟩
    next ne =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro v hv
      rcases addTerm_key hv with e | ⟨x,hx,e⟩
      · exact fun eq => ne (eq.trans e)
      · exact fun eq => head x hx (eq.trans e)

theorem merge_unique (p : Poly) : Unique (merge p) := by
  induction p with
  | nil => exact List.Pairwise.nil
  | cons t ts ih => exact addTerm_unique ih t

theorem normalize_unique (p : Poly) : Unique (normalize p) :=
  List.Pairwise.filter _ (merge_unique p)

theorem normalize_nonzero {p : Poly} {t : Term} (h : t∈normalize p) : t.2≠0 := by
  simpa using (List.mem_filter.mp h).2

def slice (b : Bool) (p : Poly) : Poly :=
  (p.filter fun t => t.1.head?==some b).map fun t => (t.1.tail,t.2)

theorem slice_cons (b x : Bool) (xs : Bits) (c : Int) (p : Poly) :
    slice b ((x::xs,c)::p)=if x=b then (xs,c)::slice b p else slice b p := by
  cases b <;> cases x <;> simp [slice]

theorem slice_fits {n : Nat} {p : Poly} (h : Fits (n+1) p) (b : Bool) :
    Fits n (slice b p) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  have l := h u (List.mem_filter.mp hu).1
  simp [l]

theorem eval_slice_false {n : Nat} {p : Poly} (h : Fits (n+1) p) (a : Bits) :
    eval (false::a) p=eval a (slice false p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have tail := ih (fun u hu => h u (by simp [hu]))
    obtain ⟨s,c⟩ := t
    cases s with
    | nil => simp at ht
    | cons b bs =>
      cases b <;> simp [eval,contained,slice_cons,indicator,tail]

theorem eval_slice_true {n : Nat} {p : Poly} (h : Fits (n+1) p) (a : Bits) :
    eval (true::a) p=eval a (slice false p)+eval a (slice true p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have tail := ih (fun u hu => h u (by simp [hu]))
    obtain ⟨s,c⟩ := t
    cases s with
    | nil => simp at ht
    | cons b bs =>
      cases b <;> simp [eval,contained,slice_cons,tail] <;> omega

theorem coefficient_slice {n : Nat} {p : Poly} (h : Fits (n+1) p)
    (b : Bool) (s : Bits) :
    coefficient (b::s) p=coefficient s (slice b p) := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have ht := h t (by simp)
    have tail := ih (fun u hu => h u (by simp [hu]))
    obtain ⟨w,c⟩ := t
    cases w with
    | nil => simp at ht
    | cons x xs =>
      cases b <;> cases x <;> simp [coefficient,slice_cons,tail]

theorem zero_base_coeff {p : Poly} (h : Fits 0 p) : coefficient [] p=eval [] p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have l := h t (by simp)
    have e : t.1=[] := List.length_eq_zero_iff.mp l
    simp [coefficient,eval,e,contained,indicator,ih (fun u hu => h u (by simp [hu]))]

theorem zero_coefficients {n : Nat} {p : Poly} (h : Fits n p)
    (z : ∀ a : Bits,a.length=n → eval a p=0) :
    ∀ s : Bits,s.length=n → coefficient s p=0 := by
  induction n generalizing p with
  | zero =>
    intro s hs
    have e : s=[] := List.length_eq_zero_iff.mp hs
    rw [e,zero_base_coeff h]
    exact z [] rfl
  | succ n ih =>
    have lo (a : Bits) (la : a.length=n) : eval a (slice false p)=0 := by
      rw [←eval_slice_false h]
      exact z (false::a) (by simp [la])
    have hi (a : Bits) (la : a.length=n) : eval a (slice true p)=0 := by
      have e := z (true::a) (by simp [la])
      rw [eval_slice_true h,lo a la,Int.zero_add] at e
      exact e
    intro s hs
    cases s with
    | nil => simp at hs
    | cons b s =>
      have l : s.length=n := by simpa using hs
      rw [coefficient_slice h]
      cases b
      · exact ih (slice_fits h false) lo s l
      · exact ih (slice_fits h true) hi s l

theorem coefficient_absent {s : Bits} {p : Poly} (h : ∀ t∈p,t.1≠s) :
    coefficient s p=0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp [coefficient,h t (by simp),ih (fun u hu => h u (by simp [hu]))]

theorem coefficient_unique {t : Term} {p : Poly} (h : Unique p) (ht : t∈p) :
    coefficient t.1 p=t.2 := by
  induction p with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ht with rfl | hm
    · simp [coefficient,coefficient_absent (fun v hv => Ne.symm (head v hv))]
    · simp [coefficient,head t hm,ih tail hm]

theorem normal_zero_iff {n : Nat} {p : Poly} (h : Fits n p) :
    normalize p=[] ↔ ∀ a : Bits,a.length=n → eval a p=0 := by
  constructor
  · intro e a _
    rw [←eval_normalize a p,e]
    rfl
  · intro z
    cases e : normalize p with
    | nil => rfl
    | cons t ts =>
      have hm : t∈normalize p := by simp [e]
      have f := fits_normalize h
      have zeros := zero_coefficients f (fun a la => (eval_normalize a p).trans (z a la))
      have eq := coefficient_unique (normalize_unique p) hm
      rw [zeros t.1 (f t hm)] at eq
      exact False.elim (normalize_nonzero hm eq.symm)

end PvsNP.CNF.BooleanPolynomial
