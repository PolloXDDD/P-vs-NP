import PvsNP.BooleanClosureCompleteness
import PvsNP.AffineDualCheck

/-! A separating formal monomial functional can be extracted from
failed row-span membership. This is dual Gaussian elimination,
not an assignment to the original SAT variables. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Affine (dot)
open Affine.Fourier (dot_symm)
open ParityProjection (value)

theorem read_value_word {m : Nat} {r : Bits} (h : r.length=m) :
    (List.range m).map (value r)=r := by
  change Affine.read m (value r)=r
  apply value_ext ((Affine.read_length _ _).trans h.symm)
  intro i
  by_cases lt : i<m
  · exact Affine.read_value _ _ lt
  · have le : r.length≤i := by omega
    have le' : (Affine.read m (value r)).length≤i := by rw [Affine.read_length]; omega
    simp [value,List.getElem?_eq_none le,List.getElem?_eq_none le']

theorem span_separate {m : Nat} {rs : List Bits} {t : Bits}
    (h : Width m rs) (tl : t.length=m) (no : ¬ Span m rs t) :
    ∃ a : Bits,a.length=m ∧ (∀ r∈rs,dot r a=false) ∧ dot t a=true := by
  have unsat : ¬∃ w : Bits,w.length=rs.length ∧ Affine.Model (targetColumns m rs t) w := by
    rintro ⟨w,wl,model⟩
    exact no ⟨w,wl,(target_exact h tl w).mp model⟩
  obtain ⟨a,gen⟩ := (Affine.Dual.generate_iff_unsat (target_bounded m rs t)).mpr unsat
  have c := Affine.Dual.generated_certificate (target_bounded m rs t) gen
  refine ⟨a,by simpa [targetColumns] using c.1,?_,?_⟩
  · intro r hr
    obtain ⟨i,il,eq⟩ := List.mem_iff_getElem.mp hr
    have e := c.2.1 i
    have col : Affine.Dual.column (targetColumns m rs t) i=r := by
      simp only [Affine.Dual.column,targetColumns,List.map_map,Function.comp_def]
      have re : (fun j => value (rs.map (value · j)) i)=(value r) := by
        funext j
        unfold value
        rw [List.getElem?_map,List.getElem?_eq_getElem il,eq]
        rfl
      rw [re,read_value_word (h r hr)]
    rw [col,dot_symm] at e
    exact e
  · have c2 := c.2.2
    rw [show Affine.Dual.charges (targetColumns m rs t)=t by
      simp only [Affine.Dual.charges,targetColumns,List.map_map,Function.comp_def]
      exact read_value_word tl,dot_symm] at c2
    exact c2

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
