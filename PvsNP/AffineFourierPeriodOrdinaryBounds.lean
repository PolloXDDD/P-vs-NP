import PvsNP.AffineFourierPeriodOrdinary

/-! Polynomial output length in the concrete unary-index code.
The bound includes the direction length. It still does not count
the transitions needed to execute the conversion on a Turing machine. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Fourier

theorem lift_ordinary_length (f : Formula) : (liftOrdinary f).length=f.length := by simp [liftOrdinary]
theorem ordinary_formula_length (f : FormCNF) : (ordinaryFormula f).length=f.length := by simp [ordinaryFormula]

theorem lift_ordinary_degree (f : Formula) : degree (liftOrdinary f)=literalCount f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [liftOrdinary,degree,List.map_cons,List.length_map,List.sum_cons,literalCount,List.flatten_cons,List.length_append] at *
    rw [ih]

theorem ordinary_formula_count (f : FormCNF) : literalCount (ordinaryFormula f)=degree f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change ((c.map ordinaryLiteral)++(ordinaryFormula f).flatten).length=c.length+degree f
    rw [List.length_append,List.length_map,show (ordinaryFormula f).flatten.length=degree f from ih]

theorem ordinary_period_length (k : Bits) (f : Formula) :
    (ordinaryPeriodInstance k f).length=f.length+literalCount f+1 := by
  rw [ordinaryPeriodInstance,ordinary_formula_length,period_instance_length,lift_ordinary_length,lift_ordinary_degree]

theorem ordinary_period_count (k : Bits) (f : Formula) :
    literalCount (ordinaryPeriodInstance k f)=3*literalCount f+f.length := by
  rw [ordinaryPeriodInstance,ordinary_formula_count,period_instance_degree,lift_ordinary_degree,lift_ordinary_length]

theorem ordinary_period_bounded {n : Nat} {f : Formula} (hf : BooleanPolynomial.Bounded n f) (k : Bits) :
    BooleanPolynomial.Bounded (f.length+n) (ordinaryPeriodInstance k f) := by
  have h := ordinary_formula_bounded (period_coordinate (lift_ordinary_coordinate f) k)
    (period_instance_bounded (lift_ordinary_bounded hf) k)
  simpa [ordinaryPeriodInstance,lift_ordinary_length] using h

theorem ordinary_period_code_bound {f : Formula} {k : Bits} (hf : BooleanPolynomial.Bounded k.length f) :
    let N := (formulaCode f).length+k.length
    (formulaCode (ordinaryPeriodInstance k f)).length≤(2*N+4)*N+N+1 := by
  let N := (formulaCode f).length+k.length
  let g := ordinaryPeriodInstance k f
  have hb := ordinary_period_bounded hf k
  have out := formula_length_le g (f.length+k.length) (by
    intro l hl
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hl
    exact Nat.le_of_lt (hb c hc l hm))
  have inp := formula_length f
  have m : f.length+k.length≤N := by omega
  have l : 3*literalCount f+f.length≤N := by omega
  have c : f.length+literalCount f+1≤N+1 := by omega
  rw [show literalCount g=3*literalCount f+f.length from ordinary_period_count k f,
    show g.length=f.length+literalCount f+1 from ordinary_period_length k f] at out
  have h := Nat.mul_le_mul (show 2*(f.length+k.length)+4≤2*N+4 by omega) l
  change (formulaCode g).length≤(2*N+4)*N+N+1
  omega

end PvsNP.CNF.Affine.Fourier
