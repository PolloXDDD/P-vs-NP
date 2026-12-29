import PvsNP.Tree.Encoding
import PvsNP.Lookup.Family

/-! Árboles binarios completos con un bit por hoja. -/
set_option autoImplicit false
namespace PvsNP.Tree

def forest : Nat → List Data
  | 0 => [.tip false, .tip true]
  | k + 1 => (forest k).flatMap fun a => (forest k).map (Data.fork a)

theorem forest_length (k : Nat) : (forest k).length = 2^(2^k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [forest, Control.length_flat (n := (forest k).length) (by intro; simp),
      ih, ← Nat.pow_add, Nat.pow_succ 2 k, Nat.mul_two]

theorem forest_nodup (k : Nat) : (forest k).Nodup := by
  induction k with
  | zero => simp [forest]
  | succ k ih =>
    rw [forest]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact Lookup.map_unique ih (fun _ _ _ _ h => (Data.fork.inj h).2)
    · apply ih.imp
      intro a b ne x hx y hy eq
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
      exact ne (Data.fork.inj eq).1

theorem mem_forest_succ {t : Data} {k : Nat} (h : t ∈ forest (k+1)) :
    ∃ a ∈ forest k, ∃ b ∈ forest k, t = Data.fork a b := by
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, ht⟩ := List.mem_map.mp h
  exact ⟨a, ha, b, hb, ht.symm⟩

theorem code_count {t : Data} {k : Nat} (h : t ∈ forest k) :
    (code t).length + 12 = 15 * 2^k := by
  induction k generalizing t with
  | zero =>
    simp only [forest, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  | succ k ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_forest_succ h
    have left := ih ha
    have right := ih hb
    simp only [code, List.length_append, show (down false).length = 3 from rfl,
      show (down true).length = 3 from rfl, show up.length = 3 from rfl, Nat.pow_succ]
    omega

def prefixSize (k : Nat) := 15 * 2^k - 12
def inputSize (k : Nat) := prefixSize k + (k + 3)

theorem code_length {t : Data} {k : Nat} (h : t ∈ forest k) :
    (code t).length = prefixSize k := by
  unfold prefixSize
  have := code_count h
  omega

theorem distinguish {k : Nat} {a b : Data} (ha : a ∈ forest k) (hb : b ∈ forest k)
    (same : ∀ p : Bits, p.length = k → (Path a p ↔ Path b p)) : a = b := by
  induction k generalizing a b with
  | zero =>
    have eq := same [] rfl
    simp only [forest, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [Path]
  | succ k ih =>
    obtain ⟨l, hl, r, hr, rfl⟩ := mem_forest_succ ha
    obtain ⟨l', hl', r', hr', rfl⟩ := mem_forest_succ hb
    have e₁ := ih hl hl' fun p hp => same (false :: p) (by simp [hp])
    have e₂ := ih hr hr' fun p hp => same (true :: p) (by simp [hp])
    rw [e₁, e₂]

end PvsNP.Tree
