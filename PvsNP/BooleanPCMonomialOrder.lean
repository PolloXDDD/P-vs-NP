import PvsNP.BooleanPCNormalForm

/-! Degree-first coordinate order, with ties broken by the
fixed binary cube enumeration. Gaps are harmless zero coordinates.
No choice of polynomial representation changes these coefficients. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open ParityProjection (words words_length word_length)

def monomialRank (n : Nat) (s : Bits) : Nat :=
  weight s*(words n).length+(words n).idxOf s

theorem cube_member {s : Bits} {n : Nat} (h : s.length=n) : s∈words n := by
  induction n generalizing s with
  | zero => simp [List.length_eq_zero_iff.mp h,words]
  | succ n ih =>
    cases s with
    | nil => simp at h
    | cons b s =>
      have e : s.length=n := by simpa using h
      cases b <;> simp [words,ih e]

theorem rank_index_bound {n : Nat} {s : Bits} (h : s.length=n) :
    (words n).idxOf s<(words n).length :=
  List.idxOf_lt_length_of_mem (cube_member h)

theorem rank_bound {n : Nat} {s : Bits} (h : s.length=n) :
    monomialRank n s<(weight s+1)*(words n).length := by
  unfold monomialRank
  rw [Nat.add_mul,Nat.one_mul]
  have b := rank_index_bound h
  omega

theorem rank_strict_degree {n : Nat} {s t : Bits} (hs : s.length=n)
    (h : weight s<weight t) : monomialRank n s<monomialRank n t := by
  have a := rank_bound hs
  have b := Nat.mul_le_mul_right (words n).length (show weight s+1≤weight t by omega)
  unfold monomialRank at *
  omega

theorem rank_injective {n : Nat} {s t : Bits} (hs : s.length=n) (ht : t.length=n)
    (eq : monomialRank n s=monomialRank n t) : s=t := by
  have w : weight s=weight t := by
    by_cases lt : weight s<weight t
    · have b := rank_strict_degree hs lt
      omega
    · by_cases gt : weight t<weight s
      · have b := rank_strict_degree ht gt
        omega
      · omega
  have e : (words n).idxOf s=(words n).idxOf t := by
    unfold monomialRank at eq
    rw [w] at eq
    omega
  have a := List.getElem_idxOf (rank_index_bound hs)
  have b := List.getElem_idxOf (rank_index_bound ht)
  have ae : (words n)[(words n).idxOf s]?=some s := by rw [List.getElem?_eq_getElem (rank_index_bound hs),a]
  have be : (words n)[(words n).idxOf t]?=some t := by rw [List.getElem?_eq_getElem (rank_index_bound ht),b]
  rw [e,be] at ae
  exact (Option.some.inj ae).symm

def degreePrefix (n d : Nat) : Nat := (d+1)*(words n).length

theorem rank_degree {n : Nat} {s : Bits} (h : s.length=n) {d : Nat} :
    monomialRank n s<degreePrefix n d ↔ weight s≤d := by
  constructor
  · intro lt
    apply Classical.byContradiction
    intro bad
    have b := Nat.mul_le_mul_right (words n).length (show d+1≤weight s by omega)
    unfold monomialRank degreePrefix at *
    omega
  · intro le
    exact Nat.lt_of_lt_of_le (rank_bound h) (Nat.mul_le_mul_right _ (by omega))

noncomputable def coord (n : Nat) (p : Poly) : Triangular.Vector := by
  classical
  exact fun i => if h : ∃ s : Bits,s.length=n ∧ monomialRank n s=i
    then odd (coefficient (Classical.choose h) p) else false

theorem coord_rank {n : Nat} {s : Bits} (h : s.length=n) (p : Poly) :
    coord n p (monomialRank n s)=odd (coefficient s p) := by
  classical
  have ex : ∃ t : Bits,t.length=n ∧ monomialRank n t=monomialRank n s := ⟨s,h,rfl⟩
  have c := Classical.choose_spec ex
  have e := rank_injective c.1 h c.2
  simp [coord,ex,e]

theorem coord_gap {n i : Nat} (h : ¬ ∃ s : Bits,s.length=n ∧ monomialRank n s=i)
    (p : Poly) : coord n p i=false := by
  classical
  simp [coord,h]

theorem coord_nil (n : Nat) : coord n []=Triangular.zero := by
  funext i
  classical
  by_cases h : ∃ s : Bits,s.length=n ∧ monomialRank n s=i
  · simp [coord,h,coefficient,odd_zero,Triangular.zero]
  · simp [coord,h,Triangular.zero]

theorem coord_append (n : Nat) (p q : Poly) :
    coord n (p++q)=Triangular.add (coord n p) (coord n q) := by
  funext i
  classical
  by_cases h : ∃ s : Bits,s.length=n ∧ monomialRank n s=i
  · obtain ⟨s,sl,rfl⟩ := h
    simp [Triangular.add,coord_rank sl,coefficient_append,odd_add]
  · simp [Triangular.add,coord_gap h]

theorem coord_equiv {n : Nat} {p q : Poly} (hp : Fits n p) (hq : Fits n q)
    (eq : Equivalent n p q) : coord n p=coord n q := by
  funext i
  classical
  by_cases h : ∃ s : Bits,s.length=n ∧ monomialRank n s=i
  · obtain ⟨s,sl,rfl⟩ := h
    rw [coord_rank sl,coord_rank sl,equivalent_coeff hp hq eq s sl]
  · simp [coord_gap h]

theorem coord_degree {n d : Nat} {p : Poly} (h : degreeOK n d p=true) :
    Triangular.Below (degreePrefix n d) (coord n p) := by
  intro i hi
  classical
  by_cases ex : ∃ s : Bits,s.length=n ∧ monomialRank n s=i
  · obtain ⟨s,sl,rfl⟩ := ex
    have no : ∀ t∈p,t.1≠s := by
      intro t ht eq
      have w := (degreeOK_iff.mp h).2 t ht
      rw [eq] at w
      have lt := (rank_degree sl).mpr w
      omega
    rw [coord_rank sl,coefficient_absent no,odd_zero]
  · exact coord_gap ex p

theorem reduce_from_prefix {n d : Nat} {p : Poly} (fit : Fits n p)
    (h : Triangular.Below (degreePrefix n d) (coord n p)) :
    degreeOK n d (reduce p)=true := by
  apply degreeOK_iff.mpr
  refine ⟨fits_reduce fit,?_⟩
  intro t ht
  have len := fits_reduce fit t ht
  have c : coord n p (monomialRank n t.1)=true := by
    rw [←coord_equiv (fits_reduce fit) fit (reduce_equiv n p),coord_rank len,
      coefficient_unique (reduce_unique p) ht,reduce_one ht,odd_one]
  apply Classical.byContradiction
  intro bad
  have le : degreePrefix n d≤monomialRank n t.1 :=
    Nat.le_of_not_gt (fun lt => bad ((rank_degree len).mp lt))
  rw [h _ le] at c
  contradiction

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
