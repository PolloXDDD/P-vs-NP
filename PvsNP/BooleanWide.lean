import PvsNP.BooleanMobius

/-! One wide disjunction has a dense Boolean-quotient polynomial.
The weighted signed transform evaluates it with just two event products. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable.Signed (indicator)
open ParityProjection (words words_length words_nodup word_length)

def wideClause (n : Nat) : Clause := (List.range n).map fun i => ⟨i,true⟩
def wideFormula (n : Nat) : Formula := [wideClause n]

theorem wide_bounded (n : Nat) : Bounded n (wideFormula n) := by
  intro c hc l hl
  simp [wideFormula] at hc
  subst c
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  exact List.mem_range.mp hi

theorem wide_semantics (w : Bits) : formulaSat w (wideFormula w.length)=w.any id := by
  apply Bool.eq_iff_iff.mpr
  change ((wideClause w.length).any (litSat w) && true)=true ↔ _
  simp only [Bool.and_true,List.any_eq_true]
  constructor
  · rintro ⟨l,hl,e⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    have lt := List.mem_range.mp hi
    exact ⟨w[i],List.getElem_mem lt,by simpa [litSat,List.getElem?_eq_getElem lt] using e⟩
  · rintro ⟨b,hb,e⟩
    obtain ⟨i,lt,eq⟩ := List.getElem_of_mem hb
    exact ⟨⟨i,true⟩,List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩,
      by simpa [litSat,List.getElem?_eq_getElem lt,eq] using e⟩

theorem mobius_zero (s : Bits) : mobius s (fun _ => 0)=0 := by
  induction s with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [mobius,ih]

theorem mobius_one (s : Bits) (h : s.any id=true) : mobius s (fun _ => 1)=0 := by
  induction s with
  | nil => contradiction
  | cons b bs ih =>
    cases b
    · exact ih (by simpa using h)
    · simp [mobius]

theorem mobius_delta (s : Bits) :
    mobius s (fun w => indicator (!(w.any id)))=(-1:Int)^(s.count true) := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simpa [mobius] using ih
    · change mobius bs (fun w => indicator (!(true || w.any id)))-
        mobius bs (fun w => indicator (!(false || w.any id)))=_
      change mobius bs (fun _ => 0)-mobius bs (fun w => indicator (!(w.any id)))=_
      rw [mobius_zero,ih]
      simp [Int.pow_succ,Int.mul_neg]

theorem wide_coefficient {n : Nat} {s : Bits} (len : s.length=n)
    (nonempty : s.any id=true) :
    coefficient s (cnfPoly n (wideFormula n))=-((-1:Int)^(s.count true)) := by
  rw [coefficient_mobius (len.symm ▸ fits_cnf n (wideFormula n))]
  have eq : mobius s (fun w => eval w (cnfPoly n (wideFormula n)))=
      mobius s (fun w => indicator (w.any id)) := by
    apply mobius_congr
    intro w l
    have e := l.trans len
    rw [←e,eval_cnf w (wideFormula w.length) (wide_bounded _),wide_semantics]
  rw [eq]
  have e : mobius s (fun w => indicator (w.any id))=
      mobius s (fun w => (1:Int)-indicator (!(w.any id))) := by
    apply mobius_congr
    intro w _
    cases w.any id <;> decide
  rw [e,mobius_sub,mobius_one s nonempty,mobius_delta,Int.zero_sub]

theorem coefficient_normalize {n : Nat} {p : Poly} (h : Fits n p)
    {s : Bits} (len : s.length=n) :
    coefficient s (normalize p)=coefficient s p := by
  rw [coefficient_mobius (len.symm ▸ fits_normalize h),coefficient_mobius (len.symm ▸ h)]
  exact mobius_congr s (fun w _ => eval_normalize w p)

theorem wide_support_present {n : Nat} {s : Bits} (len : s.length=n)
    (nonempty : s.any id=true) :
    s∈(normalize (cnfPoly n (wideFormula n))).map Prod.fst := by
  apply Classical.byContradiction
  intro no
  have absent : ∀ t∈normalize (cnfPoly n (wideFormula n)),t.1≠s := by
    intro t ht eq
    exact no (List.mem_map.mpr ⟨t,ht,eq⟩)
  have z := coefficient_absent absent
  rw [coefficient_normalize (fits_cnf n (wideFormula n)) len,wide_coefficient len nonempty] at z
  have nz : (-1:Int)^(s.count true)≠0 := Int.pow_ne_zero (by decide)
  exact nz (Int.neg_eq_zero.mp z)

theorem filter_all {α : Type} (xs : List α) : xs.filter (fun _ => true)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem filtered_words_size (n : Nat) :
    ((words n).filter (fun s => s.any id)).length+1=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [ParityProjection.words,List.filter_append,List.filter_map,
      Function.comp_def,filter_all,words_length,Nat.pow_succ] at *
    rw [Nat.add_comm _ (2^n),Nat.add_assoc,ih]
    omega

theorem wide_polynomial_exponential (n : Nat) :
    2^n≤(normalize (cnfPoly n (wideFormula n))).length+1 := by
  let q := (words n).filter (fun s => s.any id)
  have nd : q.Nodup := List.Pairwise.filter _ (words_nodup n)
  have sub : q ⊆ (normalize (cnfPoly n (wideFormula n))).map Prod.fst := by
    intro s hs
    have h := List.mem_filter.mp hs
    exact wide_support_present (word_length h.1) h.2
  have b := nd.length_le_of_subset sub
  have sz := filtered_words_size n
  change q.length+1=2^n at sz
  simp only [List.length_map] at b
  omega

end PvsNP.CNF.BooleanPolynomial

namespace PvsNP.CNF.BooleanPolynomial
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

theorem interpolate_sub (xs : List Int) (f g : Bits → Int) :
    interpolate xs (fun w => f w-g w)=interpolate xs f-interpolate xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [interpolate,ih,Int.mul_sub]
    omega

theorem interpolate_one (xs : List Int) : interpolate xs (fun _ => 1)=1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [interpolate,ih]

theorem interpolate_delta (xs : List Int) :
    interpolate xs (fun w => indicator (!(w.any id)))=(xs.map fun x => 1-x).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (1-x)*interpolate xs (fun w => indicator (!(false || w.any id)))+
      x*interpolate xs (fun w => indicator (!(true || w.any id)))=_
    change (1-x)*interpolate xs (fun w => indicator (!(w.any id)))+
      x*interpolate xs (fun _ => 0)=_
    simp [ih,interpolate_zero]

theorem wide_extension_compact (xs : List Int) :
    evalAt xs (cnfPoly xs.length (wideFormula xs.length))=
      1-(xs.map fun x => 1-x).prod := by
  rw [cnf_extension xs _ (wide_bounded _)]
  have eq : interpolate xs (fun w => indicator (formulaSat w (wideFormula xs.length)))=
      interpolate xs (fun w => 1-indicator (!(w.any id))) := by
    apply interpolate_congr
    intro w l
    rw [←l,wide_semantics]
    cases w.any id <;> decide
  rw [eq,interpolate_sub,interpolate_one,interpolate_delta]

end PvsNP.CNF.BooleanPolynomial
