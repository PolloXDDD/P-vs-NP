import PvsNP.Compactness

/-!
Tras leer a lo sumo t símbolos, la parte de una cinta que puede influir en
las r transiciones siguientes está contenida en una ventana de radio r.
Todas las máquinas de este archivo son las del modelo original.
-/
set_option autoImplicit false
namespace PvsNP.Locality

theorem move_bounds (d : Move) (i : Int) : i - 1 ≤ d.apply i ∧ d.apply i ≤ i + 1 := by
  cases d <;> simp [Move.apply] <;> omega

def Close (n : Nat) (u v : Tape) (i j : Int) : Prop :=
  ∀ z : Int, -(n : Int) ≤ z → z ≤ n → u (i + z) = v (j + z)

variable {n : Nat} {u v : Tape} {i j : Int}

theorem Close.here (h : Close n u v i j) : u i = v j := by
  simpa using h 0 (by omega) (by omega)

theorem Close.shift (h : Close (n + 1) u v i j) (d : Move) :
    Close n u v (d.apply i) (d.apply j) := by
  intro z lo hi
  cases d with
  | stay => exact h z (by omega) (by omega)
  | left =>
    change u (i - 1 + z) = v (j - 1 + z)
    rw [show i - 1 + z = i + (z - 1) by omega, show j - 1 + z = j + (z - 1) by omega]
    exact h _ (by omega) (by omega)
  | right =>
    change u (i + 1 + z) = v (j + 1 + z)
    rw [show i + 1 + z = i + (z + 1) by omega, show j + 1 + z = j + (z + 1) by omega]
    exact h _ (by omega) (by omega)

theorem Close.write (h : Close n u v i j) (a : Symbol) :
    Close n (fun k => if k = i then a else u k) (fun k => if k = j then a else v k) i j := by
  intro z lo hi
  by_cases hz : z = 0
  · subst z; simp
  · simp [show i + z ≠ i by omega, show j + z ≠ j by omega, h z lo hi]

theorem run_congr (m : Machine) (x y : Bits) (r : Nat) (c d : Config m.q)
    (state : c.state = d.state) (inp : Close r (load x) (load y) c.input d.input)
    (work : Close r c.work d.work c.head d.head) :
    m.run x [] r c = m.run y [] r d := by
  induction r generalizing c d with
  | zero => rfl
  | succ r ih =>
    have blank (k : Int) : load [] k = none := by simp [load]
    rw [Machine.run, Machine.run, blank, blank, state, inp.here, work.here]
    split
    · rfl
    · exact ih _ _ rfl (inp.shift _) ((work.write _).shift _)

/-- A los t pasos ya se obtuvo la respuesta o se conserva una configuración. -/
inductive Cut (q : Nat) where
  | halt (b : Bool)
  | live (c : Config q)

def cut (m : Machine) (x : Bits) : Nat → Config m.q → Cut m.q
  | 0, c => .live c
  | t + 1, c =>
    match m.transition c.state (load x c.input) (load [] c.cert) (c.work c.head) with
    | .halt b => .halt b
    | .step s b i j k => cut m x t (c.advance s b i j k)

def resume (m : Machine) (x : Bits) (r : Nat) : Cut m.q → Option Bool
  | .halt b => some b
  | .live c => m.run x [] r c

theorem load_before (x y : Bits) (p : Int) (hp : p < x.length) :
    load (x ++ y) p = load x p := by
  unfold load
  split
  · rfl
  · exact List.getElem?_append_left (by omega)

theorem run_append (m : Machine) (x y : Bits) (t r : Nat) (c : Config m.q)
    (h : c.input + t ≤ (x.length : Int)) :
    m.run (x ++ y) [] (t + r) c = resume m (x ++ y) r (cut m x t c) := by
  induction t generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih =>
    rw [Nat.succ_add, Machine.run, cut, load_before x y c.input (by omega)]
    cases m.transition c.state (load x c.input) (load [] c.cert) (c.work c.head) with
    | halt => rfl
    | step s b i j k =>
      apply ih
      have := move_bounds i c.input
      change i.apply c.input + t ≤ (x.length : Int)
      omega

theorem cut_range (m : Machine) (x : Bits) (t : Nat) (c d : Config m.q)
    (h : cut m x t c = .live d) :
    c.input - t ≤ d.input ∧ d.input ≤ c.input + t := by
  induction t generalizing c with
  | zero =>
    rw [cut] at h
    cases h
    simp
  | succ t ih =>
    rw [cut] at h
    split at h
    · cases h
    · rename_i s b i j k _
      have hh := ih _ h
      simp only [Config.advance] at hh
      have := move_bounds i c.input
      omega

def afterPrefix (m : Machine) (x : Bits) : Cut m.q :=
  cut m x x.length { state := m.start }

theorem eval_append (m : Machine) (x y : Bits) (r : Nat) :
    m.eval (x ++ y) [] (x.length + r) = resume m (x ++ y) r (afterPrefix m x) :=
  run_append m x y x.length r { state := m.start } (by simp)

end PvsNP.Locality
