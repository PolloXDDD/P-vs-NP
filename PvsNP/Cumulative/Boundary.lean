import PvsNP.Cumulative.Charge
import PvsNP.TimeSpace.Sequence

/-!
At every individual boundary inside the common middle, two diagonal
word executions rejecting within the same time have different
streams. No a priori work bound is needed.
-/
set_option autoImplicit false
namespace PvsNP.Cumulative
open TimeSpace Locality CNF

theorem head_range {m : Machine} {x : Bits} {t : Nat} {c : Config m.q}
    (live : atTime m x t = .live c) :
    -(t : Int) ≤ c.head ∧ c.head ≤ t := by
  induction t generalizing c with
  | zero =>
    rw [atTime,cut] at live
    cases live
    simp
  | succ t ih =>
    rw [split_time] at live
    cases h : atTime m x t with
    | halt => simp [h,jump] at live
    | live d =>
      rw [h,jump,cut] at live
      split at live
      · contradiction
      · rename_i u a i j k _
        rw [cut] at live
        cases live
        have old := ih h
        have step := move_bounds k d.head
        simp only [Config.advance]
        omega

theorem captured (m : Machine) (x : Bits) (t : Nat) : Storage m x t (2*t) := by
  apply Span.storage
  apply Radius.span
  intro i hi c hc
  have := head_range hc
  omega

noncomputable def wire (m : Machine) (x : Bits) (t p : Nat) : Bits :=
  stream m x (2*t) t {state := m.start} p

theorem wire_mix (m : Machine) {p t : Nat} {left other gap a b : Bits}
    (pos : 0 < p) (lo : left.length ≤ p) (hi : p ≤ left.length + gap.length)
    (len : left.length = other.length)
    (rx : m.eval (left ++ gap ++ a) [] t = some false)
    (ry : m.eval (other ++ gap ++ b) [] t = some false)
    (eq : wire m (left ++ gap ++ a) t p = wire m (other ++ gap ++ b) t p) :
    m.eval (left ++ gap ++ b) [] (t+t) = some false := by
  let band := Band.mk p 0
  have start : band.inside false 0 = true := by simp [band,Band.inside]; omega
  have ax : Agrees band false (left ++ gap ++ a) (left ++ gap ++ b) := by
    intro z hz
    simp only [band,Band.inside,Bool.false_eq_true,ite_false,decide_eq_true_eq] at hz
    have h : z < ((left ++ gap).length : Int) := by rw [List.length_append]; omega
    rw [load_before _ _ _ h,load_before _ _ _ h]
  have ay : Agrees band true (other ++ gap ++ b) (left ++ gap ++ b) := by
    intro z hz
    simp [band,Band.inside] at hz
    rw [List.append_assoc,List.append_assoc left]
    exact (after_start len _ _ (by omega)).symm
  have zero : rightOf p 0 = false := by simp [rightOf]; omega
  unfold wire stream at eq
  change (crossings m _ band _ _ (rightOf p 0) _).flatMap packet =
    (crossings m _ band _ _ (rightOf p 0) _).flatMap packet at eq
  rw [zero] at eq
  exact replay m band (2*t) _ false _ (Nat.le_refl _) ax ay start start
    (captured m _ t) (captured m _ t) rx ry (packets_inj eq)

def boundaries (k n : Nat) := List.range' (chunk k) (middle k n)

theorem boundary_spec {n k p : Nat} (scale : Scale n k) (hp : p ∈ boundaries k n) :
    0 < p ∧ chunk k ≤ p ∧ p ≤ chunk k + middle k n ∧ p < n*n := by
  have chunkBig : 0 < chunk k := by
    have := (volume_low k scale.large).2
    unfold chunk
    omega
  have lo := scale.lo
  have npos : 1 ≤ n := by omega
  have sq : n ≤ n*n := by simpa using Nat.mul_le_mul_left n npos
  rw [boundaries,List.mem_range'_1] at hp
  unfold middle at *
  omega

theorem wire_inj {n k p t : Nat} (scale : Scale n k) (hp : p ∈ boundaries k n)
    (m : Machine) (yes : AcceptsYes m n) {u v : Bits}
    (hu : u ∈ testSet k n) (hv : v ∈ testSet k n)
    (ru : m.eval u [] t = some false) (rv : m.eval v [] t = some false)
    (eq : wire m u t p = wire m v t p) : u = v := by
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hu
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hv
  apply congrArg (diagonal k n)
  apply Classical.byContradiction
  intro ne
  obtain ⟨fuel,ok⟩ := yes _ (instance_length scale hx hy) ((instance_sat _ hx hy).mpr ne)
  obtain ⟨pos,lo,hi,_⟩ := boundary_spec scale hp
  simp only [diagonal,instance_code] at ru rv eq ok
  have bad := wire_mix m pos (by rwa [side_length scale.large _ hx])
    (by rwa [side_length scale.large _ hx,center_length scale])
    (by rw [side_length scale.large _ hx,side_length scale.large _ hy]) ru rv eq
  exact Bool.false_ne_true (unique_answer bad ok)

end PvsNP.Cumulative
