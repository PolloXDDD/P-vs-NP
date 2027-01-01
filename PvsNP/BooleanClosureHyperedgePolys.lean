import PvsNP.BooleanClosureThreshold

/-! General signed-clause top signatures. Expansion into square-free
supports contains one full occurrence list and only strictly shorter
remaining occurrence lists, independently of signs. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

def supports : Clause → List (List Nat)
  | [] => [[]]
  | l::cs => (supports cs).map (l.index::·) ++ if l.positive then supports cs else []

def supportPoly (n : Nat) (c : Clause) : Poly :=
  (supports c).map fun is => (indexMask n is,1)

theorem supports_top (c : Clause) :
    ∃ rest, supports c=(c.map Literal.index)::rest ∧ ∀ is∈rest,is.length<c.length := by
  induction c with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons l cs ih =>
    obtain ⟨rest,eq,small⟩ := ih
    refine ⟨rest.map (l.index::·)++if l.positive then supports cs else [],?_,?_⟩
    · change ((supports cs).map (l.index::·) ++ if l.positive then supports cs else [])=_
      rw [eq]
      rfl
    · intro is hi
      rcases List.mem_append.mp hi with hi|hi
      · obtain ⟨js,hj,rfl⟩ := List.mem_map.mp hi
        have ht := small js hj
        simp
        omega
      · split at hi
        next =>
          rw [eq] at hi
          rcases List.mem_cons.mp hi with rfl|hi
          · simp
          · have e := small is hi
            simp
            omega
        next => contradiction

theorem support_fit (n : Nat) (c : Clause) : Fits n (supportPoly n c) := by
  intro t ht
  obtain ⟨is,_,rfl⟩ := List.mem_map.mp ht
  exact index_mask_length _ _

theorem support_factor (n : Nat) (l : Literal) (c : Clause) :
    supportPoly n (l::c)=mul (factor n l) (supportPoly n c) := by
  unfold supportPoly factor mono
  change (((supports c).map (l.index::·) ++ if l.positive then supports c else []).map
    (fun is => (indexMask n is,1)))=_
  cases l.positive <;> simp [mul,mulTerm,List.map_map,Function.comp_def,index_union]

theorem support_equiv {n : Nat} {c : Clause} (bd : ∀ l∈c,l.index<n) :
    Equivalent n (supportPoly n c) (clauseFalse n c) := by
  intro a al
  subst n
  induction c with
  | nil => simp [supportPoly,supports,clauseFalse,empty_mask,constant]
  | cons l cs ih =>
    rw [support_factor,eval_mul (fits_factor _ _) (support_fit _ _),odd_mul,
      eval_factor_equiv _ _ (bd l (by simp)) a rfl,ih (fun x hx => bd x (by simp [hx]))]
    change _ = odd (eval a (normalize (mul (literalFalse a.length l) (clauseFalse a.length cs))))
    rw [eval_normalize,eval_mul (fits_literal _ _) (fits_clause_false _ _),odd_mul]

theorem support_top_coefficient {n : Nat} {c : Clause} {s : Bits} (w : weight s=c.length) :
    odd (coefficient s (supportPoly n c))=(indexMask n (c.map Literal.index)==s) := by
  obtain ⟨rest,eq,small⟩ := supports_top c
  unfold supportPoly
  rw [eq,List.map_cons,coefficient]
  have absent : coefficient s (rest.map fun is => (indexMask n is,1))=0 := by
    apply coefficient_absent
    intro t ht
    obtain ⟨is,hi,rfl⟩ := List.mem_map.mp ht
    exact short_mask_ne is (by rw [w]; exact small is hi)
  rw [absent,Int.add_zero]
  split <;> simp_all [odd_zero,odd_one]

theorem clause_uniform_top {n : Nat} {c : Clause} {s : Bits}
    (bd : ∀ l∈c,l.index<n) (len : s.length=n) (w : weight s=c.length) :
    odd (coefficient s (reduce (clauseFalse n c)))=(indexMask n (c.map Literal.index)==s) := by
  rw [equivalent_coeff (fits_reduce (fits_clause_false _ _)) (support_fit _ _)
    (fun a al => (odd_reduce a _).trans ((support_equiv bd a al).symm)) s len]
  exact support_top_coefficient w

theorem uniform_product_top {n : Nat} {c : Clause} {l : Literal} {s : Bits}
    (bd : ∀ x∈c,x.index<n) (hl : l.index<n) (len : s.length=n) (w : weight s=c.length+1) :
    odd (coefficient s (mul (reduce (clauseFalse n c)) (literalFalse n l)))=
      (indexMask n (l.index::c.map Literal.index)==s) := by
  have fit := fits_clause_false n c
  have eq : Equivalent n (mul (reduce (clauseFalse n c)) (literalFalse n l)) (supportPoly n (l::c)) := by
    intro a al
    rw [←al] at fit bd hl ⊢
    rw [support_factor,eval_mul (fits_reduce fit) (fits_literal _ _),eval_mul (fits_factor _ _) (support_fit _ _),
      odd_mul,odd_mul,odd_reduce,eval_factor_equiv _ _ hl a rfl,support_equiv bd a rfl,Bool.and_comm]
  rw [equivalent_coeff (fits_mul (fits_reduce fit) (fits_literal _ _)) (support_fit _ _) eq s len]
  exact support_top_coefficient w

theorem uniform_incident_product {n : Nat} {c : Clause} {a l : Literal}
    (bd : ∀ x∈c,x.index<n) (hl : l.index<n) (ha : a∈c) (inc : a.index=l.index) :
    Equivalent n (product n (reduce (clauseFalse n c)) l)
      (if a.positive=l.positive then reduce (clauseFalse n c) else []) := by
  intro w wl
  subst n
  unfold product
  rw [odd_reduce,eval_mul (fits_reduce (fits_clause_false _ _)) (fits_literal _ _),
    odd_mul,odd_reduce,eval_clause_false w c bd,eval_literal_false w l hl]
  by_cases same : a.positive=l.positive
  · simp only [same,ite_true,odd_reduce,eval_clause_false w c bd]
    have e : litSat w a=litSat w l := by simp [litSat,inc,same]
    by_cases s : clauseSat w c=true
    · rw [s]; rfl
    · have no : litSat w a=false := by
        cases yes : litSat w a
        · rfl
        · exact False.elim (s (List.any_eq_true.mpr ⟨a,ha,yes⟩))
      rw [←e,no,Bool.eq_false_iff.mpr s]
      rfl
  · simp only [same,ite_false]
    by_cases s : clauseSat w c=true
    · rw [s]; rfl
    · have no : litSat w a=false := by
        cases yes : litSat w a
        · rfl
        · exact False.elim (s (List.any_eq_true.mpr ⟨a,ha,yes⟩))
      have e : litSat w a= !(litSat w l) := by
        unfold litSat
        rw [inc]
        cases sa : a.positive <;> cases sl : l.positive <;>
          cases v : w[l.index]?.getD false <;> simp_all
      rw [e] at no
      have yes : litSat w l=true := by cases e : litSat w l <;> simp_all
      rw [yes]
      cases clauseSat w c <;> rfl

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
