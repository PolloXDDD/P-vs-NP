import PvsNP.Locality

/-! La vista del decisor al cabo de t transiciones determina todas sus
    respuestas con r transiciones más, de forma simultánea para cada sufijo. -/

set_option autoImplicit false
namespace PvsNP.Locality

abbrev Window (r : Nat) := Fin (2 * r + 1) → Symbol

def window (r : Nat) (t : Tape) (p : Int) : Window r :=
  fun j => t (p + ((j.val : Int) - r))

theorem close_of_window {r : Nat} {u v : Tape} {i j : Int}
    (h : window r u i = window r v j) : Close r u v i j := by
  intro z lo hi
  let k : Fin (2 * r + 1) := ⟨(z + r).toNat, by omega⟩
  have e : (k.val : Int) - r = z := by dsimp [k]; omega
  have hh := congrFun h k
  simpa only [window, e] using hh

theorem close_append {r : Nat} {x y : Bits} {p : Int} (len : x.length = y.length)
    (h : Close r (load x) (load y) p p) (z : Bits) :
    Close r (load (x ++ z)) (load (y ++ z)) p p := by
  intro j lo hi
  by_cases old : p + j < (x.length : Int)
  · rw [load_before _ _ _ old, load_before y z _ (by omega)]
    exact h j lo hi
  · have hx : x.length ≤ (p + j).toNat := by omega
    have hy : y.length ≤ (p + j).toNat := by omega
    unfold load
    rw [List.getElem?_append_right hx, List.getElem?_append_right hy, len]

inductive View (q r : Nat) where
  | halt (b : Bool)
  | live (s : Fin q) (pos : Int) (inp work : Window r)

def snapshot {q : Nat} (x : Bits) (r : Nat) : Cut q → View q r
  | .halt b => .halt b
  | .live c => .live c.state c.input (window r (load x) c.input) (window r c.work c.head)

def observe (m : Machine) (r : Nat) (x : Bits) : View m.q r :=
  snapshot x r (afterPrefix m x)

theorem same_resume (m : Machine) {x y : Bits} {r : Nat} (c d : Cut m.q)
    (len : x.length = y.length) (h : snapshot x r c = snapshot y r d) (z : Bits) :
    resume m (x ++ z) r c = resume m (y ++ z) r d := by
  cases c <;> cases d <;> simp [snapshot] at h
  · simp [resume, h]
  · rcases h with ⟨state, pos, inp, work⟩
    rw [pos] at inp
    apply run_congr _ _ _ _ _ _ state
    · rw [pos]
      exact close_append len (close_of_window inp) z
    · exact close_of_window work

/-- La igualdad de las vistas persiste para cualquier consulta posterior. -/
theorem same_answer (m : Machine) {x y : Bits} {r : Nat} (len : x.length = y.length)
    (h : observe m r x = observe m r y) (z : Bits) :
    m.eval (x ++ z) [] (x.length + r) = m.eval (y ++ z) [] (y.length + r) := by
  rw [eval_append, eval_append]
  exact same_resume m _ _ len h z

def windows (r : Nat) : List (Window r) :=
  Control.tables Control.symbols none (List.finRange (2 * r + 1))

theorem mem_windows {r : Nat} (v : Window r) : v ∈ windows r :=
  Control.mem_tables _ Control.mem_symbols List.mem_finRange v

theorem windows_length (r : Nat) : (windows r).length = 3 ^ (2 * r + 1) := by
  rw [windows, Control.tables_length, List.length_finRange]
  rfl

def positions (t : Nat) : List Int :=
  (List.range (2 * t + 1)).map fun (j : Nat) => (j : Int) - t

theorem mem_positions {t : Nat} {p : Int} (lo : -(t : Int) ≤ p) (hi : p ≤ t) :
    p ∈ positions t :=
  List.mem_map.mpr ⟨(p + t).toNat, List.mem_range.mpr (by omega), by omega⟩

def views (q t r : Nat) : List (View q r) :=
  [.halt false, .halt true] ++ (List.finRange q).flatMap fun s =>
    (positions t).flatMap fun p => (windows r).flatMap fun a =>
      (windows r).map fun b => .live s p a b

theorem mem_views (m : Machine) (r : Nat) (x : Bits) :
    observe m r x ∈ views m.q x.length r := by
  unfold observe
  cases h : afterPrefix m x with
  | halt b =>
    apply List.mem_append.mpr
    left
    cases b <;> simp [snapshot]
  | live c =>
    have bounds := cut_range m x x.length { state := m.start } c h
    simp only [Int.zero_sub, Int.zero_add] at bounds
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c.state, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨c.input, mem_positions bounds.1 bounds.2,
      List.mem_flatMap.mpr ⟨_, mem_windows _,
      List.mem_map.mpr ⟨_, mem_windows _, rfl⟩⟩⟩⟩))

def capacity (q t r : Nat) : Nat := 2 + q * ((2 * t + 1) * 3 ^ (4 * r + 2))

theorem views_length (q t r : Nat) : (views q t r).length = capacity q t r := by
  let w := (windows r).length
  have count (s : Fin q) (p : Int) :
      ((windows r).flatMap fun a => (windows r).map fun b => View.live s p a b).length =
        w * w := Control.length_flat (by intro; simp [w])
  have count' (s : Fin q) :
      ((positions t).flatMap fun p => (windows r).flatMap fun a =>
        (windows r).map fun b => View.live s p a b).length =
        (positions t).length * (w * w) := Control.length_flat (count s)
  rw [views, List.length_append, Control.length_flat count', List.length_finRange,
      positions, List.length_map, List.length_range]
  unfold w capacity
  rw [windows_length, ← Nat.pow_add, show 2*r+1+(2*r+1) = 4*r+2 by omega]
  rfl

end PvsNP.Locality
