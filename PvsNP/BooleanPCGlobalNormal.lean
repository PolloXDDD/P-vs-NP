import PvsNP.BooleanPCLocalNormal

/-! A linear map on Boolean polynomials is specified by its
values on the finite monomial basis. Local support normal forms
therefore define one global linear operator, independent of
the choice of representatives of F₂ coefficients. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Triangular (Vector zero add Below)
open ParityProjection (words words_nodup word_length)

def extendRows (row : Bits → Vector) : List Bits → Poly → Vector
  | [],_ => zero
  | s::ss,p => if odd (coefficient s p) then add (row s) (extendRows row ss p) else extendRows row ss p

theorem extendRows_nil (row : Bits → Vector) (bs : List Bits) : extendRows row bs []=zero := by
  induction bs with
  | nil => rfl
  | cons s ss ih => simp [extendRows,coefficient,odd_zero,ih]

theorem extendRows_append (row : Bits → Vector) (bs : List Bits) (p q : Poly) :
    extendRows row bs (p++q)=add (extendRows row bs p) (extendRows row bs q) := by
  induction bs with
  | nil => simp [extendRows,Triangular.add_zero]
  | cons s ss ih =>
    simp only [extendRows,coefficient_append,odd_add,ih]
    cases a : odd (coefficient s p) <;> cases b : odd (coefficient s q) <;>
      simp only [Bool.xor, Bool.false_eq_true,ite_false,ite_true] <;>
      funext i <;> simp [Triangular.add,Bool.xor_left_comm]

theorem extendRows_absent (row : Bits → Vector) {bs : List Bits} {s : Bits} (h : s∉bs) (c : Int) :
    extendRows row bs [(s,c)]=zero := by
  induction bs with
  | nil => rfl
  | cons t ts ih =>
    have ne : s≠t := fun e => h (by simp [e])
    have no : s∉ts := fun e => h (by simp [e])
    simp [extendRows,coefficient,ne,odd_zero,ih no]

theorem extendRows_single (row : Bits → Vector) {bs : List Bits} (nd : bs.Nodup)
    {s : Bits} (h : s∈bs) (c : Int) :
    extendRows row bs [(s,c)]=(if odd c then row s else zero) := by
  induction bs with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl|hm
    · simp [extendRows,coefficient,extendRows_absent row absent,Triangular.add_zero]
    · have ne : s≠t := fun eq => absent (eq ▸ hm)
      simp [extendRows,coefficient,ne,odd_zero,ih tail hm]

theorem extendRows_congr {n : Nat} {p q : Poly} (eq : coord n p=coord n q)
    (row : Bits → Vector) {bs : List Bits} (fit : ∀ s∈bs,s.length=n) :
    extendRows row bs p=extendRows row bs q := by
  induction bs with
  | nil => rfl
  | cons s ss ih =>
    have e := congrFun eq (monomialRank n s)
    rw [coord_rank (fit s (by simp)),coord_rank (fit s (by simp))] at e
    simp [extendRows,e,ih (fun t ht => fit t (by simp [ht]))]

theorem coord_single (n : Nat) (s : Bits) (c : Int) :
    coord n [(s,c)]=(if odd c then coord n (monomial s) else zero) := by
  funext i
  classical
  by_cases ex : ∃ t : Bits,t.length=n ∧ monomialRank n t=i
  · obtain ⟨t,tl,rfl⟩ := ex
    rw [coord_rank tl]
    by_cases e : s=t
    · subst t
      cases b : odd c <;> simp [coefficient,b,monomial,coord_rank tl,odd_one,Triangular.zero]
    · cases b : odd c <;> simp [coefficient,e,monomial,coord_rank tl,odd_zero,Triangular.zero]
  · cases b : odd c <;> simp [coord_gap ex,Triangular.zero]

theorem coord_expansion {n : Nat} {p : Poly} (fit : Fits n p) :
    extendRows (fun s => coord n (monomial s)) (words n) p=coord n p := by
  induction p with
  | nil => rw [extendRows_nil,coord_nil]
  | cons t ts ih =>
    have tf := fit t (by simp)
    have tail := ih (fun u hu => fit u (by simp [hu]))
    change extendRows _ _ ([t]++ts)=coord n ([t]++ts)
    rw [extendRows_append,coord_append,tail]
    rcases t with ⟨s,c⟩
    rw [extendRows_single _ (words_nodup n) (cube_member tf),coord_single]

structure SupportPlan (n r D : Nat) (f : Formula) where
  atMask : Bits → List Nat
  valid : ∀ s, s.length=n → weight s≤D → MaximalSupport f r (maskVariables s) (atMask s)

noncomputable def makeSupportPlan {n r a b D : Nat} {f : Formula}
    (ex : BoundaryExpansion n f r a b) (apos : 0<a) (budget : 2*b*D≤a*r) :
    SupportPlan n r D f := by
  classical
  have h (s : Bits) (deg : weight s≤D) : ∃ T,MaximalSupport f r (maskVariables s) T :=
    support_exists ex apos budget (by simpa [mask_variables_length] using deg)
  refine ⟨fun s => if d : weight s≤D then Classical.choose (h s d) else [],?_⟩
  intro s _ deg
  simp only [dite_eq_left deg]
  exact Classical.choose_spec (h s deg)

noncomputable def globalRow {n r D : Nat} {f : Formula} (plan : SupportPlan n r D f) (s : Bits) : Vector :=
  Triangular.normal (idealSpace n (selectedFormula f (plan.atMask s))) (degreePrefix n D) (coord n (monomial s))

noncomputable def globalReduce {n r D : Nat} {f : Formula} (plan : SupportPlan n r D f) (p : Poly) : Vector :=
  extendRows (globalRow plan) (words n) p

theorem global_linear {n r D : Nat} {f : Formula} (plan : SupportPlan n r D f) (p q : Poly) :
    globalReduce plan (p++q)=add (globalReduce plan p) (globalReduce plan q) :=
  extendRows_append _ _ p q

theorem global_equiv {n r D : Nat} {f : Formula} (plan : SupportPlan n r D f)
    {p q : Poly} (pf : Fits n p) (qf : Fits n q) (eq : Equivalent n p q) :
    globalReduce plan p=globalReduce plan q :=
  extendRows_congr (coord_equiv pf qf eq) _ (fun _ h => word_length h)

/-- Restrict the global operator to polynomials all of whose
monomial supports lie inside one small clause ideal. The restriction
is exactly the ordinary ideal normal form on that polynomial. -/
theorem global_agreement {n r a b D : Nat} {f : Formula} (plan : SupportPlan n r D f)
    (bd : BooleanPolynomial.Bounded n f) (ex : BoundaryExpansion n f r a b)
    (apos : 0<a) (budget : 2*b*D≤a*r) {A : List Nat} (small : SmallSet f r A)
    {p : Poly} (pc : degreeOK n D p=true) (inc : ∀ t∈p,plan.atMask t.1⊆A) :
    globalReduce plan p=Triangular.normal (idealSpace n (selectedFormula f A))
      (degreePrefix n D) (coord n p) := by
  induction p with
  | nil => rw [globalReduce,extendRows_nil,coord_nil,Triangular.normal_zero]
  | cons t ts ih =>
    obtain ⟨pf,pd⟩ := degreeOK_iff.mp pc
    have tf := pf t (by simp)
    have td := pd t (by simp)
    have cap := (rank_degree tf).mpr td
    have tc : degreeOK n D [t]=true := degreeOK_iff.mpr
      ⟨fun u hu => pf u (by simp at hu; simp [hu]),fun u hu => pd u (by simp at hu; simp [hu])⟩
    have tsc : degreeOK n D ts=true := degreeOK_iff.mpr
      ⟨fun u hu => pf u (by simp [hu]),fun u hu => pd u (by simp [hu])⟩
    have agree := local_normal_agreement bd ex apos budget tf td cap
      (plan.valid t.1 tf td) small (inc t (by simp))
    change globalReduce plan ([t]++ts)=Triangular.normal _ _ (coord n ([t]++ts))
    rw [global_linear,coord_append,Triangular.normal_linear (coord_degree tc) (coord_degree tsc),
      ih tsc (fun u hu => inc u (by simp [hu]))]
    rcases t with ⟨s,c⟩
    rw [globalReduce,extendRows_single _ (words_nodup n) (cube_member tf),coord_single]
    split
    · rw [show globalRow plan s = Triangular.normal (idealSpace n (selectedFormula f A)) (degreePrefix n D) (coord n (monomial s)) from agree.symm]
    · rw [Triangular.normal_zero]

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
