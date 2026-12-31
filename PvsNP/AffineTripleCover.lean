import PvsNP.AffineWeightedSolve

/-! A linear dependence between indicator functions is not an equality
of canonical affine keys. Three dependent hyperplane cuts cover their
base exactly, even when every pair overlaps. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union
open DecisionDiagram.Branching.CoverTable.Signed (indicator)

theorem sum_row_test (r s : Row) (a : Bits) :
    rowTest (addRow r s) a= !(Bool.xor (rowTest r a) (rowTest s a)) := by
  unfold rowTest addRow
  simp only [dot_add]
  cases r.2 <;> cases s.2 <;> cases dot r.1 a <;> cases dot s.1 a <;> decide

theorem triple_row_cover (r s : Row) (a : Bits) :
    (rowTest r a || rowTest s a || rowTest (addRow r s) a)=true := by
  rw [sum_row_test]
  cases rowTest r a <;> cases rowTest s a <;> decide

theorem triple_row_identity (r s : Row) (a : Bits) :
    indicator (rowTest r a)+indicator (rowTest s a)+indicator (rowTest (addRow r s) a)-
      2*indicator (rowTest r a && rowTest s a)=1 := by
  rw [sum_row_test]
  cases rowTest r a <;> cases rowTest s a <;> decide

def optionTest (s : Option Space) (a : Bits) : Bool :=
  Space.test s a

theorem option_intersect_test {n : Nat} {p : Space} {rs : System} {a : Bits}
    (hp : p.Valid n) (hr : Bounded n rs) (len : a.length=n) :
    optionTest (intersect n p rs) a=(systemTest p.basis a && systemTest rs a) := by
  exact intersect_exact hp hr len

theorem add_rows_bounded {n : Nat} {r s : Row} (hr : r.1.length≤n)
    (hs : s.1.length≤n) : (addRow r s).1.length≤n := by
  change (addBits r.1 s.1).length≤n
  rw [add_bits_length]
  exact Nat.max_le.mpr ⟨hr,hs⟩

theorem triple_affine_cover {n : Nat} {p : Space} {r s : Row} {a : Bits}
    (hp : p.Valid n) (hr : r.1.length≤n) (hs : s.1.length≤n) (len : a.length=n) :
    (optionTest (intersect n p [r]) a || optionTest (intersect n p [s]) a ||
      optionTest (intersect n p [addRow r s]) a)=systemTest p.basis a := by
  rw [option_intersect_test hp (singleton_bounded hr) len,
    option_intersect_test hp (singleton_bounded hs) len,
    option_intersect_test hp (singleton_bounded (add_rows_bounded hr hs)) len]
  simp only [singleton_system_test,sum_row_test]
  cases systemTest p.basis a <;> cases rowTest r a <;> cases rowTest s a <;> decide

theorem triple_affine_identity {n : Nat} {p : Space} {r s : Row} {a : Bits}
    (hp : p.Valid n) (hr : r.1.length≤n) (hs : s.1.length≤n) (len : a.length=n) :
    indicator (optionTest (intersect n p [r]) a)+indicator (optionTest (intersect n p [s]) a)+
      indicator (optionTest (intersect n p [addRow r s]) a)-
      2*indicator (optionTest (intersect n p [r,s]) a)=indicator (systemTest p.basis a) := by
  have hb : Bounded n [r,s] := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact hr
    · exact hs
  rw [option_intersect_test hp (singleton_bounded hr) len,
    option_intersect_test hp (singleton_bounded hs) len,
    option_intersect_test hp (singleton_bounded (add_rows_bounded hr hs)) len,
    option_intersect_test hp hb len]
  simp only [singleton_system_test]
  have e : systemTest [r,s] a=(rowTest r a && rowTest s a) := by simp [systemTest]
  rw [e]
  rw [sum_row_test]
  cases systemTest p.basis a <;> cases rowTest r a <;> cases rowTest s a <;> decide

end PvsNP.CNF.Affine.Union
