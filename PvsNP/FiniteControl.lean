import PvsNP.Classes

/-! Enumerate finite controls from their tables without postulating that
    there are finitely many machines. Large lists serve proofs, not execution. -/

set_option autoImplicit false
namespace PvsNP.Control

variable {α β : Type}

/-- Assign a value from `ys` to every argument in `xs`. -/
def tables [DecidableEq α] (ys : List β) (fallback : β) : List α → List (α → β)
  | [] => [fun _ => fallback]
  | a :: xs => (tables ys fallback xs).flatMap fun f =>
      ys.map fun y x => if x = a then y else f x

theorem tables_cover [DecidableEq α] (ys : List β) (d : β) (xs : List α)
    (full : ∀ y, y ∈ ys) (f : α → β) :
    ∃ g ∈ tables ys d xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_, List.mem_cons_self, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a xs ih =>
    obtain ⟨g, hg, ok⟩ := ih
    refine ⟨fun x => if x = a then f a else g x,
      List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨f a, full _, rfl⟩⟩, ?_⟩
    intro x hx
    dsimp only
    split
    · subst x; rfl
    · exact ok x ((List.mem_cons.mp hx).resolve_left (by assumption))

theorem mem_tables [DecidableEq α] {ys : List β} (d : β) {xs : List α}
    (hy : ∀ y, y ∈ ys) (hx : ∀ x, x ∈ xs) (f : α → β) :
    f ∈ tables ys d xs := by
  obtain ⟨g, hg, h⟩ := tables_cover ys d xs hy f
  exact (show g = f from funext fun x => h x (hx x)) ▸ hg

theorem length_flat {xs : List α} {f : α → List β} {n : Nat}
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, h a, Nat.succ_mul, Nat.add_comm]

theorem tables_length [DecidableEq α] (ys : List β) (d : β) (xs : List α) :
    (tables ys d xs).length = ys.length ^ xs.length := by
  induction xs with
  | nil => simp [tables]
  | cons a xs ih =>
    rw [tables, length_flat (n := ys.length) (by intro; simp), ih,
      List.length_cons, Nat.pow_succ]

def symbols : List Symbol := [none, some false, some true]
def moves : List Move := [.left, .stay, .right]

theorem mem_symbols (b : Symbol) : b ∈ symbols := by
  cases b with
  | none => decide
  | some b => cases b <;> decide

theorem mem_moves (d : Move) : d ∈ moves := by cases d <;> simp [moves]

def actions (q : Nat) : List (Action q) :=
  [.halt false, .halt true] ++ (List.finRange q).flatMap fun s =>
    symbols.flatMap fun b => moves.flatMap fun i => moves.flatMap fun j =>
      moves.map fun k => .step s b i j k

theorem mem_actions {q : Nat} (a : Action q) : a ∈ actions q := by
  cases a with
  | halt b => cases b <;> simp [actions]
  | step s b i j k =>
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
      List.mem_flatMap.mpr ⟨b, mem_symbols b,
      List.mem_flatMap.mpr ⟨i, mem_moves i,
      List.mem_flatMap.mpr ⟨j, mem_moves j,
      List.mem_map.mpr ⟨k, mem_moves k, rfl⟩⟩⟩⟩⟩))

theorem actions_length (q : Nat) : (actions q).length = 2 + q * 81 := by
  rw [actions, List.length_append, length_flat (n := 81) (by intro; rfl),
    List.length_finRange]
  rfl

abbrev Transition (q : Nat) := Fin q → Symbol → Symbol → Symbol → Action q

def transitions (q : Nat) : List (Transition q) :=
  let w := tables (actions q) (.halt false) symbols
  let c := tables w (fun _ => .halt false) symbols
  let i := tables c (fun _ _ => .halt false) symbols
  tables i (fun _ _ _ => .halt false) (List.finRange q)

theorem mem_transitions {q : Nat} (f : Transition q) : f ∈ transitions q :=
  mem_tables _ (mem_tables _ (mem_tables _ (mem_tables _ mem_actions mem_symbols)
    mem_symbols) mem_symbols) List.mem_finRange f

theorem transitions_length (q : Nat) :
    (transitions q).length = (2 + q * 81) ^ (27 * q) := by
  simp only [transitions, tables_length, actions_length, List.length_finRange,
    show symbols.length = 3 from rfl, ← Nat.pow_mul]

def exactSize (q : Nat) : List Machine :=
  (List.finRange q).flatMap fun s => (transitions q).map fun t => ⟨q, s, t⟩

theorem exactSize_length (q : Nat) :
    (exactSize q).length = q * (2 + q * 81) ^ (27 * q) := by
  rw [exactSize, length_flat (n := (transitions q).length) (by intro; simp),
    List.length_finRange, transitions_length]

theorem mem_exactSize (q : Nat) (m : Machine) : m ∈ exactSize q ↔ m.q = q := by
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    rfl
  · cases m with
    | mk k s t =>
      intro h
      change k = q at h
      subst k
      exact List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
        List.mem_map.mpr ⟨t, mem_transitions t, rfl⟩⟩

def pool (s : Nat) : List Machine := (List.range (s + 1)).flatMap exactSize

theorem mem_pool (s : Nat) (m : Machine) : m ∈ pool s ↔ m.q ≤ s := by
  simp [pool, List.mem_flatMap, mem_exactSize, Nat.lt_succ_iff]

end PvsNP.Control
