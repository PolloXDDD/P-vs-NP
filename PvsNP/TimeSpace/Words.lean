import PvsNP.TimeSpace.Sizes

/-!
Padding for every sufficiently large target length. Tautologies on
the low variables preserve every model, including on the two mixed
inputs. The middle region is common to all pairs at fixed n and k.
-/
set_option autoImplicit false
namespace PvsNP.TimeSpace
open CNF CNFBound CircuitCNF

noncomputable def padding (n : Nat) : Formula :=
  Classical.choose (exact_padding (max n 104) (Nat.le_max_right ..))

theorem padding_ok (n : Nat) :
    Harmless (padding n) ∧ (formulaCode (padding n)).length = max n 104 :=
  Classical.choose_spec (exact_padding (max n 104) (Nat.le_max_right ..))

noncomputable def stretch (size : Nat) (f : Formula) : Formula :=
  f ++ padding (size - (formulaCode f).length)

theorem stretch_eq (size : Nat) (f : Formula) (a : Assignment) :
    Model a (stretch size f) ↔ Model a f := by
  rw [stretch,model_append]
  exact ⟨And.left,fun h => ⟨h,(padding_ok _).1 a⟩⟩

theorem stretch_len {size : Nat} {f : Formula} (room : (formulaCode f).length + 104 ≤ size) :
    (formulaCode (stretch size f)).length = size := by
  rw [stretch,formula_append,List.length_append,(padding_ok _).2]
  omega

def middle (k n : Nat) := n - 2*chunk k

structure Scale (n k : Nat) : Prop where
  large : 10 ≤ k
  lo : 4*chunk k ≤ n
  hi : n < 4*chunk (k+1)

theorem Scale.middle_room {n k : Nat} (h : Scale n k) :
    0 < middle k n ∧ (formulaCode (exclusive k)).length + 104 ≤ middle k n := by
  have room := exclusive_room k h.large
  have := h.lo
  unfold middle
  omega

theorem volume_growth {k : Nat} (hk : 10 ≤ k) : volume (k+1) ≤ 3*volume k := by
  have sq := Nat.mul_le_mul_right k hk
  have step : (k+1)*(k+1)*2 ≤ 3*(k*k) := by
    rw [Nat.succ_mul k (k+1),Nat.mul_succ k k]
    omega
  rw [volume_eq,volume_eq,Nat.pow_succ,Nat.mul_comm (2^k),←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ step

def threshold := 4*chunk 10

theorem choose_scale (n : Nat) (large : threshold ≤ n) : ∃ k, Scale n k := by
  apply Classical.byContradiction
  intro no
  have all (k : Nat) (hk : 10 ≤ k) : 4*chunk k ≤ n := by
    induction hk with
    | refl => exact large
    | @step i hi ih =>
      exact Nat.le_of_not_gt fun h => no ⟨i,hi,ih,h⟩
  have h := all (10+n) (by omega)
  have v := (volume_low (10+n) (by omega)).1
  have p := Nat.lt_two_pow_self (n := 10+n)
  unfold chunk at h
  omega

theorem Scale.bounds {n k : Nat} (h : Scale n k) :
    k ≤ n.log2 ∧ n ≤ 192 * volume k ∧ n ≤ 2 * middle k n ∧
      n = middle k n + 32 * volume k := by
  have grow := volume_growth h.large
  have lo := h.lo
  have hi := h.hi
  have small := (volume_low k h.large).1
  have big := (volume_low k h.large).2
  unfold middle chunk at *
  exact ⟨(Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega),by omega,by omega,by omega⟩

/-- Pay the padding loss only once. In the last term below use
    n ≤ 2g, where g is the middle length. -/
theorem Scale.square {n k : Nat} (h : Scale n k) :
    n*n ≤ 256 * (payload k * middle k n) * n.log2 := by
  obtain ⟨log,upper,ratio,eq⟩ := h.bounds
  let g := middle k n
  calc
    n*n = n*g + 32*volume k*n := by
      conv => lhs; rhs; rw [eq]
      rw [Nat.mul_add,Nat.mul_comm n (32*volume k)]
    _ ≤ 192*volume k*g + 32*volume k*(2*g) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ upper) (Nat.mul_le_mul_left _ ratio)
    _ = 256 * (payload k * g) * k := by
      rw [show 32*volume k*(2*g) = 64*volume k*g by
        rw [show 64 = 32*2 by decide]; ac_rfl,←Nat.add_mul,←Nat.add_mul]
      unfold volume
      rw [show 192+64=256 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ log

noncomputable def side (k : Nat) (flip : Bool) (xs : Table) : Formula :=
  stretch (chunk k) (half k flip xs)

noncomputable def center (k n : Nat) : Formula :=
  stretch (middle k n) (exclusive k)

noncomputable def instanceCNF (k n : Nat) (xs ys : Table) :=
  side k false xs ++ center k n ++ side k true ys

theorem side_length {k : Nat} (hk : 10 ≤ k) (flip : Bool) {xs : Table}
    (h : xs ∈ family k) : (formulaCode (side k flip xs)).length = chunk k :=
  stretch_len (half_room hk h flip)

theorem center_length {n k : Nat} (scale : Scale n k) :
    (formulaCode (center k n)).length = middle k n :=
  stretch_len scale.middle_room.2

theorem instance_code (k n : Nat) (xs ys : Table) :
    formulaCode (instanceCNF k n xs ys) =
      formulaCode (side k false xs) ++ formulaCode (center k n) ++ formulaCode (side k true ys) := by
  rw [instanceCNF,formula_append,formula_append]

theorem instance_length {n k : Nat} (scale : Scale n k) {xs ys : Table}
    (hx : xs ∈ family k) (hy : ys ∈ family k) :
    (formulaCode (instanceCNF k n xs ys)).length = n := by
  rw [instance_code,List.length_append,List.length_append,center_length scale,
    side_length scale.large _ hx,side_length scale.large _ hy]
  unfold middle
  have := scale.lo
  omega

theorem instance_sat {k : Nat} (n : Nat) {xs ys : Table}
    (hx : xs ∈ family k) (hy : ys ∈ family k) :
    Satisfiable (instanceCNF k n xs ys) ↔ xs ≠ ys := by
  rw [←pair_sat hx hy]
  apply exists_congr
  intro a
  change Model a (instanceCNF k n xs ys) ↔ Model a _
  simp only [instanceCNF,side,center,model_append,stretch_eq]

theorem instance_correct {k : Nat} (n : Nat) {xs ys : Table}
    (hx : xs ∈ family k) (hy : ys ∈ family k) :
    LanguageOfCNF (formulaCode (instanceCNF k n xs ys)) ↔ xs ≠ ys :=
  (language_iff_sat _).trans (instance_sat n hx hy)

end PvsNP.TimeSpace
