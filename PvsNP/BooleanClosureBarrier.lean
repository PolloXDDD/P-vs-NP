import PvsNP.BooleanClosureProofSize

/-! A general obstruction to degree-capped closure: if every
nonzero overflow row has a private coordinate, no legal
combination can use that row. If all individually legal products
already lie in the span, the row space is a fixed point. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open Affine (dot)
open ParityProjection (value)
open Affine.Fourier (dot_right_zero)

theorem dot_variable_mask (n i : Nat) (w : Bits) (h : w.length=n) (lt : i<n) :
    dot w (variableMask n i)=value w i := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    cases w with
    | nil => simp at h
    | cons b bs =>
      cases i with
      | zero => simp [variableMask,Affine.dot,dot_right_zero,value]
      | succ i =>
        have il : i<n := by omega
        have bl : bs.length=n := by simpa using h
        simpa [variableMask,Affine.dot,value] using ih i bs bl il

/-- A nonzero row has a coordinate where its bit is one and all
other row bits are zero, expressed as an exact column vector. -/
def PrivateOverflow (m : Nat) (rs : List Bits) : Prop :=
  ∀ i (hi : i<rs.length), rs[i]≠List.replicate m false →
    ∃ j : Nat,j<m ∧ rs.map (value · j)=variableMask rs.length i

theorem private_mask_zero {m : Nat} {rs : List Bits} (privateCols : PrivateOverflow m rs)
    {w : Bits} (wl : w.length=rs.length)
    (zero : sum m w rs=List.replicate m false) :
    ∀ i (hi : i<rs.length), value w i=true → rs[i]=List.replicate m false := by
  intro i hi bit
  apply Classical.byContradiction
  intro no
  obtain ⟨j,_,col⟩ := privateCols i hi no
  have e := congrArg (fun a : Bits => value a j) zero
  rw [sum_value,value_zero,col,dot_variable_mask _ _ _ wl hi,bit] at e
  contradiction

theorem sum_span_selected {m : Nat} {basisRows rs : List Bits} (h : Width m basisRows)
    (w : Bits) (allowed : ∀ i (hi : i<rs.length),value w i=true → Span m basisRows rs[i]) :
    Span m basisRows (sum m w rs) := by
  induction w generalizing rs with
  | nil => exact span_zero _ _
  | cons b bs ih =>
    cases rs with
    | nil => exact span_zero _ _
    | cons r rs =>
      have tail := ih (rs := rs) (fun i hi bt => allowed (i+1) (by simp; omega) bt)
      cases b with
      | false => exact tail
      | true =>
        have head := allowed 0 (by simp) rfl
        exact span_add h head tail

theorem extend_stable {n d : Nat} {ps qs : List Poly}
    (h : ∀ q∈qs,InSpan n d ps q) : extend n d ps qs=ps := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have mem := (member_exact (vectors_width n d ps) (coefficient_length _ _)).mpr
      (h q (by simp))
    have eq : insert n d ps q=ps := by simp [insert,mem]
    rw [extend,eq]
    exact ih (fun p hp => h p (by simp [hp]))

/-- Testing a single multiplier suffices in the special case of
private overflow columns. The hypothesis about legal products is
expressed directly on row/column matrices, not on actual assignments. -/
theorem private_operator_closed {n d : Nat} {ps : List Poly} {l : Literal}
    (cap : ∀ p∈ps,degreeOK n d p=true)
    (privateCols : PrivateOverflow (highBasis n d).length (highMatrix n d ps l))
    (retained : ∀ i (hi : i<(highMatrix n d ps l).length),
      (highMatrix n d ps l)[i]=List.replicate (highBasis n d).length false →
      ∀ hj : i<(lowMatrix n d ps l).length,
        Span (basis n d).length (vectors n d ps) (lowMatrix n d ps l)[i]) :
    ∀ q∈consequences n d ps l,InSpan n d ps q := by
  intro q hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
  have z := mask_zero (high_width n d ps l) hw
  have allowed := private_mask_zero privateCols z.1 z.2
  unfold InSpan
  rw [product_low cap w]
  apply sum_span_selected (vectors_width n d ps)
  intro i hi bit
  have dims := dimensions n d ps l
  have hi' : i<(highMatrix n d ps l).length := by omega
  exact retained i hi' (allowed i hi' bit) hi

theorem private_fixed {n d : Nat} {ps : List Poly}
    (cap : ∀ p∈ps,degreeOK n d p=true)
    (privateCols : ∀ l∈literals n,PrivateOverflow (highBasis n d).length (highMatrix n d ps l))
    (retained : ∀ l∈literals n,∀ i (hi : i<(highMatrix n d ps l).length),
      (highMatrix n d ps l)[i]=List.replicate (highBasis n d).length false →
      ∀ hj : i<(lowMatrix n d ps l).length,
        Span (basis n d).length (vectors n d ps) (lowMatrix n d ps l)[i]) :
    round n d ps=ps := by
  apply extend_stable
  intro q hq
  obtain ⟨l,hl,hq⟩ := List.mem_flatMap.mp hq
  exact private_operator_closed cap (privateCols l hl) (retained l hl) q hq

theorem fixed_barrier {n d : Nat} {f : Formula} {ps : List Poly}
    (h : BasisOK n d ps) (fixed : round n d ps=ps)
    (init : ∀ q∈initial n d f,InSpan n d ps q)
    (no : ¬ InSpan n d ps (constant n 1)) :
    ¬ ∃ ss,Calculus.verify n d f ss=true := by
  rintro ⟨ss,ok⟩
  obtain ⟨_,checked⟩ := Bool.and_eq_true_iff.mp ok
  cases e : replay n d f ss [] with
  | none => simp [e] at checked
  | some out =>
    rw [e] at checked
    have mem := List.contains_iff_mem.mp checked
    exact no (replay_included h fixed init (by simp [Included]) e _ mem).2

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
