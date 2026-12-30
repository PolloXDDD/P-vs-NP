import PvsNP.CNFBound.Family

/-!
Keep the lower-bound family inside the canonical CNF encoding at every
large enough length. Tautologies of lengths 9 and 13 supply the padding.
-/
set_option autoImplicit false
namespace PvsNP.CNFBound
open CNF CircuitCNF

def Harmless (d : Formula) : Prop := ∀ a, Model a d

theorem formula_append (f g : Formula) :
    formulaCode (f++g) = formulaCode f ++ formulaCode g := List.flatMap_append

theorem Harmless.append {d e : Formula} (hd : Harmless d) (he : Harmless e) :
    Harmless (d++e) := fun a => (model_append _ _ _).mpr ⟨hd a, he a⟩

theorem no_padding : Harmless [] := by intro a; simp [Model]

def tautology (i : Nat) : Clause := [⟨i,true⟩,⟨i,false⟩]

theorem copies_harmless (n i : Nat) : Harmless (List.replicate n (tautology i)) := by
  intro a c hc
  have e : c = tautology i := (List.eq_of_mem_replicate hc)
  subst c
  cases h : a i with
  | false => exact ⟨⟨i,false⟩,by simp [tautology],h⟩
  | true => exact ⟨⟨i,true⟩,List.mem_cons_self,h⟩

theorem copies_size (n i : Nat) :
    (formulaCode (List.replicate n (tautology i))).length = n*(4*i+9) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [List.replicate_succ,formulaCode,List.flatMap_cons,List.length_append,clause_length]
    unfold formulaCode at ih
    rw [ih,Nat.succ_mul n (4*i+9)]
    simp [tautology]
    omega

/-- The identity 13·7 ≡ 1 mod 9 selects at most eight copies of the
    second clause. The threshold 104 is convenient, without optimality. -/
theorem exact_padding (n : Nat) (h : 104 ≤ n) :
    ∃ d : Formula, Harmless d ∧ (formulaCode d).length = n := by
  let b := 7*n % 9
  let a := (n-13*b)/9
  have e : a*9 + b*13 = n := by unfold a b; omega
  refine ⟨_,(copies_harmless a 0).append (copies_harmless b 1),?_⟩
  rw [formula_append,List.length_append,copies_size,copies_size]
  exact e

def padded (d : Formula) (k : Nat) (xs : List Bits) : Bits :=
  formulaCode d ++ dataBits k xs

theorem padded_length {k : Nat} {xs : List Bits} (d : Formula) (hx : xs ∈ tables k (2^k)) :
    (padded d k xs).length = (formulaCode d).length + startSize k := by
  rw [padded,List.length_append,data_length hx]

theorem padded_code (d : Formula) (k : Nat) (xs : List Bits) (p : Bits) :
    padded d k xs ++ ask p =
      formulaCode (d ++ (exclude (graph (Lookup.vectors k) xs) ++ pin p)) := by
  simp only [padded,dataBits,ask,formula_append,List.append_assoc]

theorem remove_padding {d : Formula} (hd : Harmless d) (k : Nat) (xs : List Bits) (p : Bits) :
    LanguageOfCNF (padded d k xs ++ ask p) ↔ LanguageOfCNF (dataBits k xs ++ ask p) := by
  rw [padded_code,dataBits,ask,← formula_append,language_iff_sat,language_iff_sat]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,((model_append _ _ _).mp h).2⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(model_append _ _ _).mpr ⟨hd a,h⟩⟩

end PvsNP.CNFBound
