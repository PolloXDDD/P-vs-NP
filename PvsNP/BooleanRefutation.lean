import PvsNP.BooleanCNF

/-! An integer Boolean-quotient refutation is an explicit list of
multipliers, one for each clause. The identity sum_i h_i F_i = 1
uses the false-indicator polynomial F_i of that clause. The checker
does not enumerate assignments. Soundness and completeness are
separate from the existence of short refutations. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Refutation
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

abbrev Certificate := List Poly

def WellFormed (n : Nat) (f : Formula) (hs : Certificate) : Prop :=
  hs.length=f.length ∧ ∀ p∈hs,Fits n p

def wellFormed (n : Nat) (f : Formula) (hs : Certificate) : Bool :=
  hs.length==f.length && hs.all (fun p => p.all (fun t => t.1.length==n))

theorem well_formed_iff (n : Nat) (f : Formula) (hs : Certificate) :
    wellFormed n f hs=true ↔ WellFormed n f hs := by
  simp [wellFormed,WellFormed,Fits,List.all_eq_true]

def combine (n : Nat) : Formula → Certificate → Poly
  | c::cs,h::hs => mul h (clauseFalse n c) ++ combine n cs hs
  | _,_ => []

theorem fits_combine {n : Nat} (f : Formula) (hs : Certificate)
    (h : ∀ p∈hs,Fits n p) : Fits n (combine n f hs) := by
  induction f generalizing hs with
  | nil => simp [combine,Fits]
  | cons c cs ih =>
    cases hs with
    | nil => simp [combine,Fits]
    | cons p ps =>
      intro t ht
      rcases List.mem_append.mp ht with hm|hm
      · exact fits_mul (h p (by simp)) (fits_clause_false n c) t hm
      · exact ih ps (fun q hq => h q (by simp [hq])) t hm

def residual (n : Nat) (f : Formula) (hs : Certificate) : Poly :=
  normalize (sub (combine n f hs) (constant n 1))

def check (n : Nat) (f : Formula) (hs : Certificate) : Bool :=
  wellFormed n f hs && (residual n f hs).isEmpty

theorem check_iff_identity {n : Nat} {f : Formula} {hs : Certificate} :
    check n f hs=true ↔ WellFormed n f hs ∧
      ∀ a : Bits,a.length=n → eval a (combine n f hs)=1 := by
  simp only [check,Bool.and_eq_true_iff,well_formed_iff,List.isEmpty_iff]
  constructor
  · rintro ⟨h,z⟩
    refine ⟨h,fun a len => ?_⟩
    have e := (normal_zero_iff (fits_sub (fits_combine f hs h.2) (fits_constant n 1))).mp z a len
    rw [eval_sub, show constant n 1=constant a.length 1 by rw [len],eval_constant] at e
    omega
  · rintro ⟨h,id⟩
    refine ⟨h,(normal_zero_iff (fits_sub (fits_combine f hs h.2) (fits_constant n 1))).mpr ?_⟩
    intro a len
    rw [eval_sub,id a len,show constant n 1=constant a.length 1 by rw [len],eval_constant]
    decide

theorem combine_sat (a : Bits) (f : Formula) (hs : Certificate)
    (h : ∀ p∈hs,Fits a.length p) (b : Bounded a.length f)
    (yes : formulaSat a f=true) : eval a (combine a.length f hs)=0 := by
  induction f generalizing hs with
  | nil => rfl
  | cons c cs ih =>
    cases hs with
    | nil => rfl
    | cons p ps =>
      have hc : clauseSat a c=true := List.all_eq_true.mp yes c (by simp)
      have hcs : formulaSat a cs=true := List.all_eq_true.mpr
        (fun d hd => List.all_eq_true.mp yes d (by simp [hd]))
      rw [combine,eval_append,eval_mul (h p (by simp)) (fits_clause_false a.length c),
        eval_clause_false a c (b c (by simp)),hc,
        ih ps (fun q hq => h q (by simp [hq])) (fun d hd => b d (by simp [hd])) hcs]
      simp [indicator]

theorem sound {n : Nat} {f : Formula} {hs : Certificate}
    (b : Bounded n f) (h : check n f hs=true) : ¬ Satisfiable f := by
  obtain ⟨wf,id⟩ := check_iff_identity.mp h
  rintro sat
  obtain ⟨a,len,yes⟩ := (bounded_sat b).mp sat
  have z : eval a (combine n f hs)=0 := by
    subst n
    exact combine_sat a f hs wf.2 b yes
  have e := id a len
  omega

/-- Universal telescoping certificate: multiply the falsity of each
clause by the conjunction of the clauses strictly after it. -/
def telescoping (n : Nat) : Formula → Certificate
  | [] => []
  | _::cs => cnfPoly n cs :: telescoping n cs

theorem telescoping_wf (n : Nat) (f : Formula) : WellFormed n f (telescoping n f) := by
  induction f with
  | nil => simp [WellFormed,telescoping]
  | cons c cs ih =>
    refine ⟨by simp [telescoping,ih.1],?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hm
    · exact fits_cnf n cs
    · exact ih.2 p hm

theorem telescoping_identity (a : Bits) (f : Formula) (b : Bounded a.length f) :
    eval a (combine a.length f (telescoping a.length f))+
      eval a (cnfPoly a.length f)=1 := by
  induction f with
  | nil => simp [combine,cnfPoly,eval,eval_constant]
  | cons c cs ih =>
    have hc := b c (by simp)
    have hcs : Bounded a.length cs := fun d hd => b d (by simp [hd])
    rw [telescoping,combine,eval_append,eval_mul (fits_cnf a.length cs) (fits_clause_false a.length c),
      eval_clause_false a c hc,eval_cnf a cs hcs,eval_cnf a (c::cs) b]
    have e := ih hcs
    rw [eval_cnf a cs hcs] at e
    change indicator (formulaSat a cs)*indicator (!(clauseSat a c))+eval a (combine a.length cs (telescoping a.length cs))+indicator (clauseSat a c && formulaSat a cs)=1
    cases h1 : clauseSat a c <;> cases h2 : formulaSat a cs <;> simp [h2,indicator] at e ⊢ <;> omega

theorem complete {n : Nat} {f : Formula} (b : Bounded n f) (h : ¬ Satisfiable f) :
    check n f (telescoping n f)=true := by
  refine check_iff_identity.mpr ⟨telescoping_wf n f,?_⟩
  intro a len
  subst n
  have bad : formulaSat a f=false := by
    cases e : formulaSat a f
    · rfl
    · exact False.elim (h ((bounded_sat b).mpr ⟨a,rfl,e⟩))
  have e := telescoping_identity a f b
  rw [eval_cnf a f b,bad] at e
  simp [indicator] at e
  exact e

theorem exists_iff_unsat {n : Nat} {f : Formula} (b : Bounded n f) :
    (∃ hs : Certificate,check n f hs=true) ↔ ¬ Satisfiable f :=
  ⟨fun ⟨_hs,h⟩ => sound b h,fun h => ⟨telescoping n f,complete b h⟩⟩


/-- Safe external entry point: reject masks too narrow for the formula
rather than relying on a caller's boundedness premise. -/
def boundedCheck (n : Nat) (f : Formula) : Bool :=
  f.all (fun c => c.all (fun l => l.index<n))

theorem bounded_check_iff (n : Nat) (f : Formula) :
    boundedCheck n f=true ↔ Bounded n f := by
  simp [boundedCheck,Bounded,List.all_eq_true]

def verify (n : Nat) (f : Formula) (hs : Certificate) : Bool :=
  boundedCheck n f && check n f hs

theorem verify_sound {n : Nat} {f : Formula} {hs : Certificate}
    (h : verify n f hs=true) : ¬ Satisfiable f :=
  sound ((bounded_check_iff n f).mp (Bool.and_eq_true_iff.mp h).1) (Bool.and_eq_true_iff.mp h).2

theorem verify_complete {n : Nat} {f : Formula} (b : Bounded n f) (h : ¬ Satisfiable f) :
    verify n f (telescoping n f)=true :=
  Bool.and_eq_true_iff.mpr ⟨(bounded_check_iff n f).mpr b,complete b h⟩

def verifyCNF (f : Formula) (hs : Certificate) : Bool :=
  verify (formulaCode f).length f hs

theorem verify_cnf_iff_unsat (f : Formula) :
    (∃ hs,verifyCNF f hs=true) ↔ ¬ Satisfiable f := by
  constructor
  · rintro ⟨_,h⟩
    exact verify_sound h
  · intro h
    have b : Bounded (formulaCode f).length f := fun _ hc _ hl => lit_lt_formula hc hl
    exact ⟨telescoping (formulaCode f).length f,verify_complete b h⟩

end PvsNP.CNF.BooleanPolynomial.Refutation
