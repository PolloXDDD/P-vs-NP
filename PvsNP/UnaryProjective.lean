import PvsNP.UnaryNormalize

/-! Normalize each key before exact consolidation and after every
pair fusion. All loops retain their certified length fuel. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight.Projective
open BooleanPolynomial (Congruent congr_add congr_mul)

def normalizedCompact (p : Int) (s : Sum) : Sum := compact p (s.map (normalizeTerm p))

theorem normalized_compact_value (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (normalizedCompact p s) a) (value s a) :=
  (compact_value p _ a).trans (normalize_sum_exact p s a)

theorem normalized_compact_length (p : Int) (s : Sum) : (normalizedCompact p s).length≤s.length := by
  simpa [normalizedCompact] using compact_length p (s.map (normalizeTerm p))

def compressLoop (p : Int) : Nat → Sum → Sum
  | 0,s => s
  | fuel+1,s =>
    match mergeOnce p s with
    | none => s
    | some t => compressLoop p fuel (normalizedCompact p t)

theorem compress_loop_value (p : Int) (fuel : Nat) (s : Sum) (a : Assignment) :
    Congruent p (value (compressLoop p fuel s) a) (value s a) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    unfold compressLoop
    split
    next => rfl
    next t eq =>
      exact (ih _).trans ((normalized_compact_value p t a).trans (merge_once_value eq a))

theorem compress_loop_length (p : Int) (fuel : Nat) (s : Sum) :
    (compressLoop p fuel s).length≤s.length := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    unfold compressLoop
    split
    next => exact Nat.le_refl _
    next t eq =>
      have h := merge_once_length eq
      have v := Nat.le_trans (ih (normalizedCompact p t)) (normalized_compact_length p t)
      omega

def compress (p : Int) (s : Sum) : Sum := compressLoop p s.length (normalizedCompact p s)

theorem compress_value (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (compress p s) a) (value s a) :=
  (compress_loop_value p s.length (normalizedCompact p s) a).trans (normalized_compact_value p s a)

theorem compress_length (p : Int) (s : Sum) : (compress p s).length≤s.length :=
  Nat.le_trans (compress_loop_length p s.length _) (normalized_compact_length p s)

/-- Length fuel suffices to reach a local fixed point: each successful
pair fusion reduces the list length. -/
theorem compress_loop_fixed (p : Int) (fuel : Nat) (s : Sum) (h : s.length≤fuel) :
    mergeOnce p (compressLoop p fuel s)=none := by
  induction fuel generalizing s with
  | zero =>
    have e : s=[] := List.length_eq_zero_iff.mp (by omega)
    subst s
    rfl
  | succ fuel ih =>
    unfold compressLoop
    split
    next eq => exact eq
    next t eq =>
      have le := normalized_compact_length p t
      have lt := merge_once_length eq
      exact ih _ (by omega)

theorem compress_fixed (p : Int) (s : Sum) : mergeOnce p (compress p s)=none :=
  compress_loop_fixed p s.length _ (normalized_compact_length p s)

end PvsNP.CNF.UnaryWeight.Projective
