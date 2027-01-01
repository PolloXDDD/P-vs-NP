import PvsNP.BooleanClosureLinear

/-! Exact image of a linear map restricted to a zero-overflow kernel.
Both matrices share the same coefficient positions. Generators
of the kernel are returned by Gaussian elimination, then mapped to
the retained output coordinates. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Affine (dot Model addBits)
open Affine.Fourier (dot_symm dot_right_zero)
open ParityProjection (value)

def columns (m : Nat) (rs : List Bits) : Affine.System :=
  (List.range m).map fun i => (rs.map (value · i),false)

theorem columns_bounded (m : Nat) (rs : List Bits) :
    Affine.Bounded rs.length (columns m rs) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  simp

theorem columns_homogeneous (m : Nat) (rs : List Bits) : Kernel (columns m rs) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem zero_columns_iff {m : Nat} {rs : List Bits} (h : Width m rs) (w : Bits) :
    Model (columns m rs) w ↔ sum m w rs=List.replicate m false := by
  constructor
  · intro mod
    apply value_ext (by simp [sum_length h])
    intro i
    rw [value_zero,sum_value]
    by_cases lt : i<m
    · have q := mod (rs.map (value · i),false)
        (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)
      rw [dot_symm]
      exact q
    · have eq : rs.map (value · i)=List.replicate rs.length false := by
        apply List.map_eq_replicate_iff.mpr
        intro r hr
        have z : r.length≤i := by rw [h r hr]; omega
        simp [value,List.getElem?_eq_none z]
      rw [eq,dot_right_zero]
  · intro z r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    change dot (rs.map (value · i)) w=false
    rw [dot_symm,←sum_value m w rs i,z,value_zero]

theorem sum_composition {m k : Nat} {rs ks : List Bits} (hr : Width m rs)
    (_hk : Width k ks) (w : Bits) :
    sum m (sum k w ks) rs=sum m w (ks.map fun a => sum m a rs) := by
  have hw : Width m (ks.map fun a => sum m a rs) := by
    intro r h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact sum_length hr a
  apply value_ext ((sum_length hr _).trans (sum_length hw _).symm)
  intro i
  rw [sum_value,sum_dot]
  rw [sum_value (rs := ks.map fun a => sum m a rs)]
  have eq : (ks.map fun a => dot a (rs.map (value · i))) =
      (ks.map fun a => value (sum m a rs) i) := by
    apply List.map_congr_left
    intro a _
    exact (sum_value m a rs i).symm
  simpa only [List.map_map,Function.comp_def] using congrArg (dot w) eq

def masks (m : Nat) (overflow : List Bits) : List Bits :=
  kernelGenerators overflow.length (columns m overflow)

def image (m k : Nat) (overflow low : List Bits) : List Bits :=
  (masks m overflow).map fun w => sum k w low

theorem masks_spec (m : Nat) (overflow : List Bits) :
    Width overflow.length (masks m overflow) ∧
      (masks m overflow).length≤overflow.length ∧
      (∀ w∈masks m overflow, Model (columns m overflow) w) ∧
      (∀ a : Bits,a.length=overflow.length → Model (columns m overflow) a →
        ∃ mask : Bits, mask.length=(masks m overflow).length ∧
          sum overflow.length mask (masks m overflow)=a) :=
  kernel_generators_spec (columns_bounded m overflow) (columns_homogeneous m overflow)

theorem mask_zero {m : Nat} {overflow : List Bits} (h : Width m overflow)
    {w : Bits} (hw : w∈masks m overflow) :
    w.length=overflow.length ∧ sum m w overflow=List.replicate m false := by
  have a := masks_spec m overflow
  exact ⟨a.1 w hw,(zero_columns_iff h w).mp (a.2.2.1 w hw)⟩

theorem image_count (m k : Nat) (overflow low : List Bits) :
    (image m k overflow low).length≤overflow.length := by
  simpa [image] using (masks_spec m overflow).2.1

theorem image_complete {m k : Nat} {overflow low : List Bits}
    (ho : Width m overflow) (hl : Width k low) (w : Bits)
    (wl : w.length=overflow.length) (zero : sum m w overflow=List.replicate m false) :
    ∃ a : Bits,a.length=(image m k overflow low).length ∧
      sum k a (image m k overflow low)=sum k w low := by
  obtain ⟨a,al,eq⟩ := (masks_spec m overflow).2.2.2 w wl ((zero_columns_iff ho w).mpr zero)
  refine ⟨a,by simpa [image] using al,?_⟩
  unfold image
  rw [←sum_composition hl (masks_spec m overflow).1,eq]

theorem image_sound {m k : Nat} {overflow low : List Bits}
    (ho : Width m overflow) (hl : Width k low) (a : Bits) :
    ∃ w : Bits,w.length=overflow.length ∧
      sum m w overflow=List.replicate m false ∧
      sum k a (image m k overflow low)=sum k w low := by
  let w := sum overflow.length a (masks m overflow)
  have h := masks_spec m overflow
  refine ⟨w,sum_length h.1 a,?_,?_⟩
  · change sum m (sum overflow.length a (masks m overflow)) overflow=_
    rw [sum_composition ho h.1]
    have eq : (masks m overflow).map (fun a => sum m a overflow)=
        List.replicate (masks m overflow).length (List.replicate m false) := by
      apply List.map_eq_replicate_iff.mpr
      intro x hx
      exact (mask_zero ho hx).2
    rw [eq]
    have helper (a : Bits) (z : Nat) : sum m a (List.replicate z (List.replicate m false))=List.replicate m false := by
      induction a generalizing z with
      | nil => rfl
      | cons b bs ih =>
        cases z with
        | zero => rfl
        | succ z =>
          cases b
          · exact ih z
          · rw [show sum m (true::bs) (List.replicate (z+1) (List.replicate m false)) =
                addBits (List.replicate m false) (sum m bs (List.replicate z (List.replicate m false))) from rfl,
              ih]
            simpa using Affine.Fourier.xor_self_word (List.replicate m false)
    exact helper a _
  · exact (sum_composition hl h.1 a).symm

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
