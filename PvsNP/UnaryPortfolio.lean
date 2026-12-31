import PvsNP.UnaryProjective

/-! Choose the smaller of two exact compressed sums. This guarantees
local non-regression in term count, not a comparison of all later stages
or of wall-clock runtime. -/
set_option autoImplicit false
namespace PvsNP.CNF.UnaryWeight.Portfolio
open BooleanPolynomial (Congruent congr_add congr_mul)

def prefer (s t : Sum) : Sum := if s.length≤t.length then s else t

theorem prefer_exact {p : Int} {s t : Sum} (a : Assignment)
    (h : Congruent p (value s a) (value t a)) :
    Congruent p (value (prefer s t) a) (value t a) := by
  unfold prefer
  split
  · exact h
  · rfl

theorem prefer_left (s t : Sum) : (prefer s t).length≤s.length := by
  unfold prefer
  split <;> omega

theorem prefer_right (s t : Sum) : (prefer s t).length≤t.length := by
  unfold prefer
  split <;> omega

def compress (p : Int) (s : Sum) : Sum :=
  prefer (Projective.compress p s) (UnaryWeight.compress p s)

theorem compress_value (p : Int) (s : Sum) (a : Assignment) :
    Congruent p (value (compress p s) a) (value s a) := by
  have b := UnaryWeight.compress_value p s a
  have c := Projective.compress_value p s a
  exact (prefer_exact a (c.trans b.symm)).trans b

theorem compress_min (p : Int) (s : Sum) :
    (compress p s).length≤(Projective.compress p s).length ∧
    (compress p s).length≤(UnaryWeight.compress p s).length :=
  ⟨prefer_left _ _,prefer_right _ _⟩

theorem compress_length (p : Int) (s : Sum) : (compress p s).length≤s.length :=
  Nat.le_trans (compress_min p s).2 (UnaryWeight.compress_length p s)

end PvsNP.CNF.UnaryWeight.Portfolio
