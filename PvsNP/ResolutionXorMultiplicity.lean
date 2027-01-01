import PvsNP.ResolutionMaskFactors

/-! The canonical XOR factor word contains precisely the indices with
odd occurrence multiplicity, including repeated/aliased wire labels. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof

def occurrenceParity (a : Nat) : List Nat→Bool
  | [] => false
  | x::xs => Bool.xor (a==x) (occurrenceParity a xs)

theorem occurrence_append (a : Nat) (xs ys : List Nat) :
    occurrenceParity a (xs++ys)=Bool.xor (occurrenceParity a xs) (occurrenceParity a ys) := by
  induction xs with
  | nil => simp [occurrenceParity]
  | cons x xs ih =>
    simp only [List.cons_append,occurrenceParity,ih]
    exact Bool.xor_assoc _ _ _ |>.symm

theorem occurrence_eval (a : Nat) (xs : List Nat) (z : Bool) :
    evaluateFactors true (fun i => a==i) z xs=Bool.xor z (occurrenceParity a xs) := by
  induction xs generalizing z with
  | nil => cases z <;> rfl
  | cons x xs ih =>
    change evaluateFactors true (fun i => a==i) (Bool.xor z (a==x)) xs =
      Bool.xor z (Bool.xor (a==x) (occurrenceParity a xs))
    rw [ih,Bool.xor_assoc]

theorem occurrence_normalize (a : Nat) (xs : List Nat) :
    occurrenceParity a (normalizeFactors true xs)=occurrenceParity a xs := by
  have h := normalize_semantics true (fun i => a==i) false xs
  rw [occurrence_eval,occurrence_eval] at h
  simpa using h.symm

theorem occurrence_absent {a : Nat} {xs : List Nat} (h : a∉xs) :
    occurrenceParity a xs=false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : a≠x := fun e => h (by simp [e])
    have hn : a∉xs := fun e => h (List.mem_cons_of_mem _ e)
    simp [occurrenceParity,ne,ih hn]

theorem occurrence_strict {a : Nat} {xs : List Nat} (h : xs.Pairwise (·<·)) :
    occurrenceParity a xs=true ↔ a∈xs := by
  induction xs with
  | nil => simp [occurrenceParity]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    by_cases e : a=x
    · subst a
      have absent : x∉xs := fun hm => Nat.lt_irrefl _ (head x hm)
      simp [occurrenceParity,occurrence_absent absent]
    · have ne : (a==x)=false := by simp [e]
      rw [occurrenceParity,ne]
      simpa [e] using ih tail

theorem normalize_xor_mem (a : Nat) (xs : List Nat) :
    a∈normalizeFactors true xs ↔ occurrenceParity a xs=true := by
  rw [← occurrence_strict (normalize_strict true xs),occurrence_normalize]

theorem normalize_xor_eq {xs ys : List Nat}
    (h : ∀ a,occurrenceParity a xs=occurrenceParity a ys) :
    normalizeFactors true xs=normalizeFactors true ys := by
  apply strict_lists_eq (normalize_strict _ _) (normalize_strict _ _)
  intro a
  rw [normalize_xor_mem,normalize_xor_mem,h]

theorem normalize_xor_eq_iff (xs ys : List Nat) :
    normalizeFactors true xs=normalizeFactors true ys ↔
      ∀ a,occurrenceParity a xs=occurrenceParity a ys := by
  constructor
  · intro h a
    rw [← occurrence_normalize a xs,← occurrence_normalize a ys,h]
  · exact normalize_xor_eq

end PvsNP.CNF.ResolutionProof
