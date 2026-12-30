import PvsNP.Cumulative.Packet

/-!
A unit input-head motion crosses at most one distinct boundary.
Summing the encoded transcripts at arbitrarily many boundaries can
therefore be charged to the sum of instantaneous work radii.
-/
set_option autoImplicit false
namespace PvsNP.Cumulative
open TimeSpace Locality

def rightOf (p : Nat) (i : Int) : Bool := decide ((p : Int) ≤ i)

theorem where_inside (p : Nat) (i : Int) (b : Bool) :
    Band.inside ⟨p,0⟩ b i = true ↔ b = rightOf p i := by
  cases b <;> simp [Band.inside,rightOf] <;> omega

theorem unique_boundary {p q : Nat} {i : Int} (d : Move)
    (hp : rightOf p i ≠ rightOf p (d.apply i))
    (hq : rightOf q i ≠ rightOf q (d.apply i)) : p = q := by
  have := move_bounds d i
  unfold rightOf at hp hq
  by_cases a : (p : Int) ≤ i <;> by_cases b : (q : Int) ≤ i <;>
    simp [a,b] at hp hq <;> omega

noncomputable def stream (m : Machine) (x : Bits) (R t : Nat) (c : Config m.q)
    (p : Nat) : Bits :=
  (crossings m x ⟨p,0⟩ R t (rightOf p c.input) c).flatMap packet

theorem stream_step {m : Machine} {x : Bits} {c : Config m.q}
    {u : Fin m.q} {a : Symbol} {i j k : Move} (step : act m x c = .step u a i j k)
    (R t p : Nat) :
    let d := c.advance u a i j k
    (stream m x R (t+1) c p).length =
      (if rightOf p c.input = rightOf p d.input then 0 else (packet (mark R d)).length)
        + (stream m x R t d p).length := by
  let d := c.advance u a i j k
  unfold stream
  simp only [crossings,step,where_inside]
  by_cases h : rightOf p c.input = rightOf p d.input
  · simp [d] at h
    simp [h]
  · have e : (!rightOf p c.input) = rightOf p d.input := by
      cases e₁ : rightOf p c.input <;> cases e₂ : rightOf p d.input <;> simp_all
    simp only [d] at e h
    simp [h,e]

theorem sum_add {A : Type} (xs : List A) (f g : A → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

@[simp] theorem sum_zero (xs : List Nat) : (xs.map (fun _ => 0)).sum = 0 := by
  induction xs <;> simp_all

theorem one_charge (ps : List Nat) (nd : ps.Nodup) (d : Move) (i : Int) (bill : Nat) :
    (ps.map (fun p => if rightOf p i = rightOf p (d.apply i) then 0 else bill)).sum ≤ bill := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    split
    · rw [Nat.zero_add]; exact ih tail
    next hp =>
      have same : ps.map (fun q => if rightOf q i = rightOf q (d.apply i) then 0 else bill) =
          ps.map (fun _ => 0) := by
        apply List.map_congr_left
        intro q hq
        split
        · rfl
        next bad => exact False.elim (no ((unique_boundary d hp bad).symm ▸ hq))
      rw [same]
      simp

def Schedule (m : Machine) (x : Bits) (t : Nat) (c : Config m.q) (r : Nat → Nat) : Prop :=
  ∀ j, j ≤ t → ∀ d, cut m x j c = .live d → Stored (r j) d

def bill (q : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | t+1, r => (q.log2 + 5*r 1 + 5) + bill q t (fun j => r (j+1))

theorem bill_time (q t : Nat) (r : Nat → Nat) : t ≤ bill q t r := by
  induction t generalizing r with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have := ih (fun j => r (j+1))
    rw [bill]
    omega

theorem bill_formula (q t : Nat) (r : Nat → Nat) :
    bill q t r = (q.log2+5)*t + 5*((List.range' 1 t).map r).sum := by
  induction t generalizing r with
  | zero => simp [bill]
  | succ t ih =>
    rw [bill,ih,List.range'_succ,List.map_cons,List.sum_cons,Nat.mul_succ]
    have shift : List.range' 2 t = (List.range' 1 t).map (fun j => j+1) := by
      have e : (fun j : Nat => j+1) = (1+·) := funext fun _ => Nat.add_comm ..
      rw [e,List.map_add_range']
    rw [shift,List.map_map,Function.comp_def]
    omega

theorem total_charge (m : Machine) (x : Bits) (R t : Nat) (c : Config m.q)
    (ps : List Nat) (nd : ps.Nodup) (r : Nat → Nat) (space : Schedule m x t c r) :
    (ps.map (fun p => (stream m x R t c p).length)).sum ≤ bill m.q t r := by
  induction t generalizing c r with
  | zero => simp [stream,crossings,bill]
  | succ t ih =>
    cases h : act m x c with
    | halt => simp [stream,crossings,h]
    | step u a i j k =>
      let d := c.advance u a i j k
      have tail : Schedule m x t d (fun z => r (z+1)) := by
        intro z hz e he
        apply space (z+1) (by omega) e
        unfold act at h
        rw [cut,h]
        exact he
      have small : Stored (r 1) d := tail 0 (by omega) d rfl
      have len : (packet (mark R d)).length ≤ m.q.log2 + 5*r 1 + 5 := by
        rw [packet_length]
        have := radius_le R small
        omega
      have charge := Nat.le_trans (one_charge ps nd i c.input _) len
      simp only [stream_step h,bill]
      rw [sum_add]
      exact Nat.add_le_add charge (ih d _ tail)

end PvsNP.Cumulative
