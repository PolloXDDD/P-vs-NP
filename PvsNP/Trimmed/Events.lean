import PvsNP.Cumulative.Lower

/-!
Only count steps crossing a specified set of input boundaries.
The charge at a crossing can be clipped at the information required
at that boundary. The packets themselves are never truncated.
-/

set_option autoImplicit false
namespace PvsNP.Trimmed
open TimeSpace Locality Cumulative

/-- A packet scheme may use the common observation window R.
    An entire concatenation must determine the list of marks. -/
structure Scheme where
  encode : {q R : Nat} → Mark q R → Bits
  unique : ∀ {q R : Nat} {xs ys : List (Mark q R)},
    xs.flatMap encode = ys.flatMap encode → xs = ys

noncomputable def dense : Scheme := ⟨packet, packets_inj⟩

/-- Transition indices start at one. A halt adds no event. -/
def events (m : Machine) (x : Bits) (ps : List Nat) : Nat → Config m.q → List Nat
  | 0, _ => []
  | t+1, c =>
    match act m x c with
    | .halt _ => []
    | .step u a i j k =>
      let d := c.advance u a i j k
      let rest := (events m x ps t d).map (· + 1)
      if ps.any (fun p => rightOf p c.input != rightOf p d.input)
      then 1 :: rest else rest

def times (m : Machine) (x : Bits) (ps : List Nat) (t : Nat) :=
  events m x ps t {state := m.start}

theorem events_sublist (m : Machine) (x : Bits) (ps : List Nat) (t : Nat) (c : Config m.q) :
    (events m x ps t c).Sublist (List.range' 1 t) := by
  induction t generalizing c with
  | zero => simp [events]
  | succ t ih =>
    rw [events,List.range'_succ]
    cases act m x c with
    | halt => simp
    | step u a i j k =>
      have sub := (ih (c.advance u a i j k)).map (· + 1)
      have shift : (fun j : Nat => j + 1) = (1 + ·) := funext fun _ => Nat.add_comm ..
      rw [shift,List.map_add_range',←shift] at sub
      dsimp only
      split
      · exact sub.cons_cons _
      · exact sub.cons _

/-- Changing the budget after a halt cannot change the observations.
    The observation radius stays fixed on both sides. -/
theorem crossings_stable (m : Machine) (x : Bits) (b : Band) (R : Nat)
    {t u : Nat} {c : Config m.q} {v : Bool} (side : Bool)
    (a : m.run x [] t c = some v) (a' : m.run x [] u c = some v) :
    crossings m x b R t side c = crossings m x b R u side c := by
  induction t generalizing c u side with
  | zero => simp [Machine.run] at a
  | succ t ih =>
    cases u with
    | zero => simp [Machine.run] at a'
    | succ u =>
      rw [Machine.run] at a a'
      rw [crossings,crossings]
      cases step : act m x c with
      | halt => rfl
      | step p z i j k =>
        unfold act at step
        rw [step] at a a'
        dsimp only
        split
        · exact ih _ a a'
        · exact congrArg (List.cons _) (ih _ a a')

def record (s : Scheme) (m : Machine) (x : Bits) (R t : Nat) (c : Config m.q)
    (p : Nat) : Bits :=
  (crossings m x ⟨p,0⟩ R t (rightOf p c.input) c).flatMap s.encode

theorem record_step (s : Scheme) {m : Machine} {x : Bits} {c : Config m.q}
    {u : Fin m.q} {a : Symbol} {i j k : Move} (step : act m x c = .step u a i j k)
    (R t p : Nat) :
    let d := c.advance u a i j k
    (record s m x R (t+1) c p).length =
      (if rightOf p c.input = rightOf p d.input then 0 else (s.encode (mark R d)).length)
        + (record s m x R t d p).length := by
  let d := c.advance u a i j k
  unfold record
  simp only [crossings,step,where_inside]
  by_cases h : rightOf p c.input = rightOf p d.input
  · simp [d] at h
    simp [h]
  · have e : (!rightOf p c.input) = rightOf p d.input := by
      cases e₁ : rightOf p c.input <;> cases e₂ : rightOf p d.input <;> simp_all
    simp only [d] at e h
    simp [h,e]

theorem sum_mono (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun a ha => h a (List.mem_cons_of_mem x ha)))

/-- Clipping is subadditive. A transition that crosses no selected
    boundary contributes zero, even when it changes the work tape. -/
theorem step_charge (ps : List Nat) (nd : ps.Nodup) (i : Move) (z : Int)
    (D v : Nat) (tail : Nat → Nat) :
    (ps.map (fun p => min D ((if rightOf p z = rightOf p (i.apply z) then 0 else v)
      + tail p))).sum ≤
    (if ps.any (fun p => rightOf p z != rightOf p (i.apply z)) then min D v else 0)
      + (ps.map (fun p => min D (tail p))).sum := by
  let head := fun p => if rightOf p z = rightOf p (i.apply z) then 0 else min D v
  apply Nat.le_trans (sum_mono ps _ (fun p => head p + min D (tail p)) (by
    intro p _
    unfold head
    split <;> omega))
  rw [sum_add]
  apply Nat.add_le_add_right
  split
  · exact one_charge ps nd i z _
  next no =>
    have zero : ps.map head = ps.map (fun _ => 0) := by
      apply List.map_congr_left
      intro p hp
      unfold head
      split
      · rfl
      next ne => exact False.elim (no (List.any_eq_true.mpr ⟨p,hp,by simpa using ne⟩))
    rw [zero,sum_zero]
    exact Nat.le_refl _

/-- Upper bounds on packet lengths need only hold at live times. -/
def Covers (s : Scheme) (m : Machine) (x : Bits) (R t : Nat)
    (c : Config m.q) (w : Nat → Nat) : Prop :=
  ∀ i, i ≤ t → ∀ d, cut m x i c = .live d → (s.encode (mark R d)).length ≤ w i

def capped (D : Nat) (w : Nat → Nat) (is : List Nat) : Nat :=
  (is.map (fun i => min D (w i))).sum

theorem event_charge (s : Scheme) (m : Machine) (x : Bits) (R t : Nat) (c : Config m.q)
    (ps : List Nat) (nd : ps.Nodup) (D : Nat) (w : Nat → Nat)
    (cost : Covers s m x R t c w) :
    (ps.map (fun p => min D (record s m x R t c p).length)).sum ≤
      capped D w (events m x ps t c) := by
  induction t generalizing c w with
  | zero => simp [record,crossings,events,capped]
  | succ t ih =>
    cases h : act m x c with
    | halt => simp [record,crossings,events,h,capped]
    | step u a i j k =>
      let d := c.advance u a i j k
      have tail : Covers s m x R t d (fun z => w (z+1)) := by
        intro z hz e he
        apply cost (z+1) (by omega) e
        unfold act at h
        rw [cut,h]
        exact he
      have len : (s.encode (mark R d)).length ≤ w 1 := tail 0 (by omega) d rfl
      have bound := step_charge ps nd i c.input D (s.encode (mark R d)).length
        (fun p => (record s m x R t d p).length)
      simp only [record_step s h]
      apply Nat.le_trans bound
      have rest := ih d _ tail
      rw [events,h]
      dsimp only
      by_cases active : (ps.any (fun p => rightOf p c.input != rightOf p (i.apply c.input))) = true
      · have e : (ps.any (fun p => rightOf p c.input != rightOf p d.input)) = true := active
        rw [ite_eq_left active,ite_eq_left e]
        simp only [capped,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
        exact Nat.add_le_add (by omega) rest
      · have e : ¬(ps.any (fun p => rightOf p c.input != rightOf p d.input)) = true := active
        rw [ite_eq_right active,ite_eq_right e,Nat.zero_add]
        simp only [capped,List.map_map,Function.comp_def]
        exact rest

end PvsNP.Trimmed
