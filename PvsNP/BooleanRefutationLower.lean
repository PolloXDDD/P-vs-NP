import PvsNP.BooleanRefutationCost
import PvsNP.BooleanWide

/-! An explicit exponential lower bound for this *sparse multiplier*
proof representation. A wide positive clause plus n negative unit
clauses has an elementary contradiction; nevertheless every checked
identity in this representation needs at least 2^n-1 multiplier
terms on the unit clauses. This is not a general proof-complexity
or machine-time lower bound. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Refutation
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open ParityProjection (words words_nodup word_length)

def negativeUnits (n : Nat) : Formula :=
  (List.range n).map fun i => [⟨i,false⟩]

def wideConflict (n : Nat) : Formula := wideClause n::negativeUnits n

theorem units_bounded (n : Nat) : Bounded n (negativeUnits n) := by
  intro c hc l hl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  simp at hl
  subst l
  exact List.mem_range.mp hi

theorem conflict_bounded (n : Nat) : Bounded n (wideConflict n) := by
  intro c hc l hl
  rcases List.mem_cons.mp hc with rfl|hm
  · exact wide_bounded n _ (by simp [wideFormula]) _ hl
  · exact units_bounded n c hm l hl

theorem units_sat (a : Bits) :
    formulaSat a (negativeUnits a.length)= !(a.any id) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    cases e : a.any id
    · rfl
    · obtain ⟨b,hb,htrue⟩ := List.any_eq_true.mp e
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hb
      have hc : [⟨i,false⟩] ∈ negativeUnits a.length :=
        List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
      have bad := List.all_eq_true.mp yes _ hc
      simp [clauseSat,litSat,List.getElem?_eq_getElem hi,eq] at bad
      rw [bad] at htrue
      contradiction
  · intro yes
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have lt := List.mem_range.mp hi
    have hfalse : a[i]=false := by
      cases e : a[i]
      · rfl
      · have bad : a.any id=true := List.any_eq_true.mpr ⟨a[i],List.getElem_mem lt,e⟩
        simp [bad] at yes
    simp [clauseSat,litSat,List.getElem?_eq_getElem lt,hfalse]

theorem wide_clause_sat (a : Bits) : clauseSat a (wideClause a.length)=a.any id := by
  simpa [wideFormula,formulaSat] using wide_semantics a

theorem conflict_unsat (n : Nat) : ¬ Satisfiable (wideConflict n) := by
  intro h
  obtain ⟨a,len,yes⟩ := (bounded_sat (conflict_bounded n)).mp h
  subst n
  change (clauseSat a (wideClause a.length) && formulaSat a (negativeUnits a.length))=true at yes
  rw [wide_clause_sat,units_sat] at yes
  cases e : a.any id <;> simp [e] at yes

theorem unit_false_length (n i : Nat) : (clauseFalse n [⟨i,false⟩]).length≤1 := by
  rw [clauseFalse]
  apply Nat.le_trans (normalize_length _)
  rw [mul_length]
  simp [literalFalse,varPoly,clauseFalse,constant]

theorem unit_combine_length (n : Nat) (f : Formula) (hs : Certificate)
    (h : ∀ c∈f,∃ i : Nat,c=[⟨i,false⟩]) : (combine n f hs).length≤terms hs := by
  induction f generalizing hs with
  | nil => simp [combine]
  | cons c cs ih =>
    cases hs with
    | nil => simp [combine,terms]
    | cons p ps =>
      obtain ⟨i,rfl⟩ := h c (by simp)
      rw [combine,List.length_append,mul_length,terms]
      exact Nat.add_le_add (by
        simpa using Nat.mul_le_mul_left p.length (unit_false_length n i))
        (ih ps (fun d hd => h d (by simp [hd])))

theorem units_combine_length (n : Nat) (hs : Certificate) :
    (combine n (negativeUnits n) hs).length≤terms hs := by
  apply unit_combine_length
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact ⟨i,rfl⟩

/-- Any checked refutation has the *same* function for its tail:
the indicator that at least one variable is true. -/
theorem tail_function {n : Nat} {p : Poly} {ps : Certificate}
    (h : check n (wideConflict n) (p::ps)=true) (a : Bits) (len : a.length=n) :
    eval a (combine n (negativeUnits n) ps)=1-indicator (!(a.any id)) := by
  subst n
  obtain ⟨wf,identity⟩ := check_iff_identity.mp h
  have hp := wf.2 p (by simp)
  have hps : ∀ q∈ps,Fits a.length q := fun q hq => wf.2 q (by simp [hq])
  have eq := identity a rfl
  change eval a (mul p (clauseFalse a.length (wideClause a.length)) ++
    combine a.length (negativeUnits a.length) ps)=1 at eq
  have hc : ∀ l∈wideClause a.length,l.index<a.length :=
    fun l hl => wide_bounded a.length _ (by simp [wideFormula]) l hl
  rw [eval_append,eval_mul hp (fits_clause_false _ _),eval_clause_false a _ hc,wide_clause_sat] at eq
  cases e : a.any id with
  | false =>
    have yes : formulaSat a (negativeUnits a.length)=true := by rw [units_sat,e]; rfl
    rw [combine_sat a _ ps hps (units_bounded _) yes]
    simp only [Bool.not_false,indicator]
    decide
  | true =>
    rw [e] at eq
    simp only [Bool.not_true,indicator,Bool.false_eq_true,ite_false,Int.mul_zero,Int.zero_add,Int.sub_zero] at eq ⊢
    exact eq

theorem tail_support {n : Nat} {p : Poly} {ps : Certificate}
    (h : check n (wideConflict n) (p::ps)=true)
    {s : Bits} (len : s.length=n) (nonempty : s.any id=true) :
    s∈(combine n (negativeUnits n) ps).map Prod.fst := by
  have wf := (check_iff_identity.mp h).1
  have fit := fits_combine (negativeUnits n) ps (fun q hq => wf.2 q (by simp [hq]))
  have ec : coefficient s (combine n (negativeUnits n) ps)= -((-1:Int)^(s.count true)) := by
    rw [coefficient_mobius (len.symm ▸ fit)]
    have e : mobius s (fun w => eval w (combine n (negativeUnits n) ps))=
        mobius s (fun w => 1-indicator (!(w.any id))) := by
      exact mobius_congr s (fun w l => tail_function h w (l.trans len))
    rw [e,mobius_sub,mobius_one s nonempty,mobius_delta,Int.zero_sub]
  apply Classical.byContradiction
  intro no
  have absent : ∀ t∈combine n (negativeUnits n) ps,t.1≠s :=
    fun t ht eq => no (List.mem_map.mpr ⟨t,ht,eq⟩)
  have z := coefficient_absent absent
  rw [ec] at z
  exact (Int.pow_ne_zero (by decide : (-1:Int)≠0)) (Int.neg_eq_zero.mp z)

theorem exponential_tail {n : Nat} {p : Poly} {ps : Certificate}
    (h : check n (wideConflict n) (p::ps)=true) : 2^n≤terms ps+1 := by
  let q := (words n).filter (fun s => s.any id)
  have nd : q.Nodup := List.Pairwise.filter _ (words_nodup n)
  have sub : q ⊆ (combine n (negativeUnits n) ps).map Prod.fst := by
    intro s hs
    have e := List.mem_filter.mp hs
    exact tail_support h (word_length e.1) e.2
  have bound := nd.length_le_of_subset sub
  have sz : q.length+1=2^n := filtered_words_size n
  simp only [List.length_map] at bound
  have up := units_combine_length n ps
  omega

theorem exponential_certificate {n : Nat} {hs : Certificate}
    (h : check n (wideConflict n) hs=true) : 2^n≤terms hs+1 := by
  cases hs with
  | nil =>
    have wf := (check_iff_identity.mp h).1
    simp [WellFormed,wideConflict] at wf
  | cons p ps =>
    have e := exponential_tail h
    simp only [terms]
    omega


theorem first_nonempty {n : Nat} {p : Poly} {ps : Certificate}
    (h : check n (wideConflict n) (p::ps)=true) : p≠[] := by
  intro ep
  subst p
  let a := List.replicate n false
  have len : a.length=n := by simp [a]
  have emptyAny : a.any id=false := by simp [a,List.any_replicate]
  have eq := (check_iff_identity.mp h).2 a len
  change eval a (mul [] (clauseFalse n (wideClause n))++combine n (negativeUnits n) ps)=1 at eq
  change eval a (combine n (negativeUnits n) ps)=1 at eq
  rw [tail_function h a len,emptyAny] at eq
  contradiction

theorem exact_lower {n : Nat} {hs : Certificate}
    (h : check n (wideConflict n) hs=true) : 2^n≤terms hs := by
  cases hs with
  | nil =>
    have wf := (check_iff_identity.mp h).1
    simp [WellFormed,wideConflict] at wf
  | cons p ps =>
    have e := exponential_tail h
    have hp := List.length_pos_iff.mpr (first_nonempty h)
    simp only [terms]
    omega

theorem negative_clause_length (n i : Nat) :
    (clausePoly n [⟨i,false⟩]).length≤2 := by
  unfold clausePoly
  apply Nat.le_trans (normalize_length _)
  have h := unit_false_length n i
  simp [sub,neg,constant]
  omega

theorem unit_cnf_length (n : Nat) (f : Formula)
    (h : ∀ c∈f,∃ i : Nat,c=[⟨i,false⟩]) :
    (cnfPoly n f).length≤2^f.length := by
  induction f with
  | nil => simp [cnfPoly,constant]
  | cons c cs ih =>
    obtain ⟨i,rfl⟩ := h c (by simp)
    rw [cnfPoly,List.length_cons,Nat.pow_succ]
    apply Nat.le_trans (normalize_length _)
    rw [mul_length,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul (negative_clause_length n i) (ih (fun d hd => h d (by simp [hd])))

theorem unit_telescoping_terms (n : Nat) (f : Formula)
    (h : ∀ c∈f,∃ i : Nat,c=[⟨i,false⟩]) :
    terms (telescoping n f)+1≤2^f.length := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have ht : ∀ d∈cs,∃ i : Nat,d=[⟨i,false⟩] := fun d hd => h d (by simp [hd])
    have h1 := unit_cnf_length n cs ht
    have h2 := ih ht
    rw [telescoping,terms,List.length_cons,Nat.pow_succ]
    omega

/-- A simple explicit certificate that attains the lower bound. -/
def optimal (n : Nat) : Certificate :=
  constant n 1 :: telescoping n (negativeUnits n)

theorem optimal_checked (n : Nat) : check n (wideConflict n) (optimal n)=true := by
  have wf := telescoping_wf n (negativeUnits n)
  refine check_iff_identity.mpr ⟨⟨by simp [optimal,wideConflict,wf.1],?_⟩,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hm
    · exact fits_constant _ _
    · exact wf.2 p hm
  · intro a len
    subst n
    rw [optimal,wideConflict,combine,eval_append,eval_mul (fits_constant _ _) (fits_clause_false _ _),
      eval_constant,Int.one_mul,eval_clause_false a _ (fun l hl => wide_bounded a.length _
        (by simp [wideFormula]) l hl),wide_clause_sat]
    have e := telescoping_identity a (negativeUnits a.length) (units_bounded _)
    rw [eval_cnf a _ (units_bounded _),units_sat] at e
    omega

theorem optimal_terms (n : Nat) : terms (optimal n)=2^n := by
  apply Nat.le_antisymm _ (exact_lower (optimal_checked n))
  have b := unit_telescoping_terms n (negativeUnits n) (fun c hc => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨i,rfl⟩)
  have hn : (negativeUnits n).length=n := by simp [negativeUnits]
  rw [hn] at b
  change 1+terms (telescoping n (negativeUnits n))≤2^n
  omega

theorem exact_minimum (n : Nat) :
    (∃ hs,check n (wideConflict n) hs=true ∧ terms hs=2^n) ∧
    ∀ hs,check n (wideConflict n) hs=true → 2^n≤terms hs :=
  ⟨⟨optimal n,optimal_checked n,optimal_terms n⟩,fun _ => exact_lower⟩

end PvsNP.CNF.BooleanPolynomial.Refutation
