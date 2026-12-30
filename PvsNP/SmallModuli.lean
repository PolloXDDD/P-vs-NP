import PvsNP.ModulusCover

/-! Uniform deterministic SAT criterion using n+1 odd moduli at most
4n+3. Both the modular weighted evaluator and grouped scalar evaluator
can use this criterion, with logarithmic-size residues. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.ModulusCover
open DecisionDiagram.Branching.CoverTable
open DecisionDiagram.Branching.CoverTable.Signed
  (indicator groupedModCount grouped_mod_modelCount)

def smallModulus (n i : Nat) : Int := 2*(↑n : Int)+3+2*(↑i : Int)
def smallPoint (n i : Nat) : Int := (↑n : Int)+2+(↑i : Int)

theorem small_modulus_pos (n i : Nat) : 0<smallModulus n i := by
  unfold smallModulus
  omega

theorem small_modulus_bound {n i : Nat} (hi : i≤n) :
    smallModulus n i≤4*(↑n : Int)+3 := by
  unfold smallModulus
  omega

theorem small_point_true (n i : Nat) : Congruent (smallModulus n i) (2*smallPoint n i) 1 := by
  unfold Congruent
  have e : 2*smallPoint n i=1+smallModulus n i*1 := by
    unfold smallPoint smallModulus
    omega
  rw [e,Int.add_mul_emod_self_left]

theorem small_point_false (n i : Nat) : Congruent (smallModulus n i) (2*(1-smallPoint n i)) 1 := by
  unfold Congruent
  have e : 2*(1-smallPoint n i)=1+smallModulus n i*(-1) := by
    unfold smallPoint smallModulus
    omega
  rw [e,Int.add_mul_emod_self_left]

/-- A nonzero integer count of at most 2^n has a nonzero residue
for at least one of these n+1 small odd moduli. -/
theorem small_moduli_detect {n : Nat} {c : Int} (nn : 0≤c) (ub : c≤countScale n) :
    0<c ↔ ∃ i≤n,c%smallModulus n i≠0 := by
  constructor
  · intro pos
    apply Classical.byContradiction
    intro no
    have every : ∀ i,i≤n → (2*(↑n : Int)+3+2*(↑i : Int)) ∣ c := by
      intro i hi
      apply Int.dvd_of_emod_eq_zero
      apply Classical.byContradiction
      intro ne
      exact no ⟨i,hi,ne⟩
    have e := common_multiple_large n
      (a := 2*(↑n : Int)+3) (L := c) (by omega) (by omega) pos every
    unfold countScale at ub
    omega
  · rintro ⟨i,hi,ne⟩
    have e : c≠0 := by
      intro z
      apply ne
      simp [z]
    omega

theorem replicate_two_product (n : Nat) :
    (List.replicate n (2:Int)).prod=countScale n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.prod_cons,ih,countScale,Int.pow_succ]; ac_rfl

def smallScale (n i : Nat) : Int :=
  residueProduct (smallModulus n i) (List.replicate n 2)

theorem small_scale_exact (n i : Nat) :
    smallScale n i=countScale n%smallModulus n i := by
  rw [smallScale,residueProduct_exact,replicate_two_product]

def smallExtension (n i : Nat) (f : Formula) : Int :=
  residueWeighted (smallModulus n i) f.length (compile f (List.range n))
    (List.replicate n (smallPoint n i))

def smallWeightedCount (n i : Nat) (f : Formula) : Int :=
  (smallScale n i*smallExtension n i f)%smallModulus n i

theorem small_weighted_count_exact {n : Nat} {f : Formula} (h : Bounded n f) (i : Nat) :
    smallWeightedCount n i f=cubeCount n f%smallModulus n i := by
  unfold smallWeightedCount smallExtension
  rw [small_scale_exact,residueWeighted_exact,←Int.mul_emod]
  have e := weighted_signed_exact (compile_rectangular f (List.range n))
    (xs := List.replicate n (smallPoint n i)) (by simp [compile])
  rw [e]
  have c := scale_interpolate (small_point_false n i) (small_point_true n i)
    n (fun w => indicator (accepts f.length (compile f (List.range n)) w))
  unfold Congruent at c
  rw [c,cubeCount_modelCount h]
  simp only [DecisionDiagram.Branching.CoverTable.Signed.modelCount,compile,List.length_map,List.length_range]

theorem small_weighted_count_range (n i : Nat) (f : Formula) :
    0≤smallWeightedCount n i f ∧ smallWeightedCount n i f<smallModulus n i := by
  unfold smallWeightedCount
  exact ⟨Int.emod_nonneg _ (by have := small_modulus_pos n i; omega),
    Int.emod_lt_of_pos _ (small_modulus_pos n i)⟩

def smallWeightedSAT (n : Nat) (f : Formula) : Bool :=
  (List.range (n+1)).any (fun i => smallWeightedCount n i f != 0)

def smallGroupedSAT (n : Nat) (f : Formula) : Bool :=
  let rs := compile f (List.range n)
  (List.range (n+1)).any (fun i => groupedModCount (smallModulus n i) f.length rs != 0)

theorem small_weighted_sat_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    smallWeightedSAT n f=true ↔ Satisfiable f := by
  unfold smallWeightedSAT
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,small_weighted_count_exact h]
  constructor
  · rintro ⟨i,hi,ne⟩
    exact ⟨i,by omega,ne⟩
  · rintro ⟨i,hi,ne⟩
    exact ⟨i,by omega,ne⟩

theorem small_grouped_sat_correct {n : Nat} {f : Formula} (h : Bounded n f) :
    smallGroupedSAT n f=true ↔ Satisfiable f := by
  unfold smallGroupedSAT
  rw [List.any_eq_true,←cubeCount_sat h,
    small_moduli_detect (cubeCount_nonneg n f) (total_indicator_bound n _)]
  simp only [List.mem_range,bne_iff_ne,grouped_mod_modelCount _ h]
  constructor
  · rintro ⟨i,hi,ne⟩
    exact ⟨i,by omega,ne⟩
  · rintro ⟨i,hi,ne⟩
    exact ⟨i,by omega,ne⟩

theorem small_grouped_sat_all (f : Formula) :
    smallGroupedSAT (formulaCode f).length f=true ↔ Satisfiable f :=
  small_grouped_sat_correct (fun _ hc _ hl => lit_lt_formula hc hl)

theorem small_weighted_sat_all (f : Formula) :
    smallWeightedSAT (formulaCode f).length f=true ↔ Satisfiable f :=
  small_weighted_sat_correct (fun _ hc _ hl => lit_lt_formula hc hl)

/-- For every modulus in the family, every nonzero reduced grouped
coefficient is bounded by a linear function of the variable count,
regardless of the number of clauses processed. -/
theorem small_grouped_coefficient {n i : Nat} (hi : i≤n) (rs : List Row) (k : Nat)
    {e : DecisionDiagram.Branching.CoverTable.Signed.GroupEntry}
    (h : e∈DecisionDiagram.Branching.CoverTable.Signed.gModStage (smallModulus n i) rs k) :
    0<e.2 ∧ e.2<4*(↑n : Int)+3 := by
  have b := DecisionDiagram.Branching.CoverTable.Signed.g_mod_stage_range
    (small_modulus_pos n i) rs k h
  exact ⟨b.1,Int.lt_of_lt_of_le b.2 (small_modulus_bound hi)⟩

end PvsNP.CNF.BooleanPolynomial.ModulusCover
