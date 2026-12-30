import PvsNP.Simulation.Output

/-!
A small language of word programs. Registers have natural-number names,
but each program has a static largest name. The cost relation counts
assignments and tests, including the unsuccessful final loop test.
-/
set_option autoImplicit false
namespace PvsNP.Printer
open Simulation Simulation.Stacks

abbrev Mem := Nat → Bits

def set (s : Mem) (i : Nat) (w : Bits) : Mem := fun j => if j=i then w else s j

@[simp] theorem set_same (s : Mem) (i : Nat) (w : Bits) : set s i w i = w := by simp [set]

@[simp] theorem set_other (s : Mem) (i j : Nat) (w : Bits) (h : j≠i) :
    set s i w j = s j := by simp [set,h]

inductive Value where
  | clear
  | copy (i : Nat)
  | cons (b : Bool) (i : Nat)
  | drop (i : Nat)
  | pushTop (src dst : Nat)

def Value.eval (s : Mem) : Value → Bits
  | .clear => []
  | .copy i => s i
  | .cons b i => b :: s i
  | .drop i => (s i).tail
  | .pushTop i j => match (s i).head? with
    | none => s j
    | some b => b :: s j

def Value.high : Value → Nat
  | .clear => 0
  | .copy i | .cons _ i | .drop i => i
  | .pushTop i j => max i j

inductive Code where
  | assign (i : Nat) (a : Value)
  | seq (first second : Code)
  | test (i : Nat) (z : Symbol) (yes no : Code)
  | loop (i : Nat) (body : Code)

def Code.high : Code → Nat
  | .assign i a => max i a.high
  | .seq u v => max u.high v.high
  | .test i _ u v => max i (max u.high v.high)
  | .loop i u => max i u.high

inductive Runs : Code → Mem → Mem → Nat → Prop where
  | assign (i : Nat) (a : Value) (s : Mem) :
      Runs (.assign i a) s (set s i (a.eval s)) 1
  | seq {c d : Code} {s t v : Mem} {n k : Nat} :
      Runs c s t n → Runs d t v k → Runs (.seq c d) s v (n+k)
  | yes {i : Nat} {z : Symbol} {u v : Code} {s t : Mem} {n : Nat} :
      (s i).head? = z → Runs u s t n → Runs (.test i z u v) s t (n+1)
  | no {i : Nat} {z : Symbol} {u v : Code} {s t : Mem} {n : Nat} :
      (s i).head? ≠ z → Runs v s t n → Runs (.test i z u v) s t (n+1)
  | done {i : Nat} {u : Code} {s : Mem} :
      s i = [] → Runs (.loop i u) s s 1
  | more {i : Nat} {u : Code} {s t v : Mem} {n k : Nat} :
      s i ≠ [] → Runs u s t n → Runs (.loop i u) t v k → Runs (.loop i u) s v (n+k+1)
  | weaken {c : Code} {s t : Mem} {n k : Nat} :
      Runs c s t n → n ≤ k → Runs c s t k

/-- The first b registers are preserved. -/
def Keeps (b : Nat) (s t : Mem) : Prop := ∀ i, i < b → t i = s i

namespace Keeps
variable {b d : Nat} {s t u : Mem}

theorem refl (b : Nat) (s : Mem) : Keeps b s s := fun _ _ => rfl
theorem trans (h : Keeps b s t) (k : Keeps b t u) : Keeps b s u :=
  fun i hi => (k i hi).trans (h i hi)
theorem restrict (h : Keeps b s t) (le : d ≤ b) : Keeps d s t :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi le)
theorem write {i : Nat} (w : Bits) (le : b ≤ i) : Keeps b s (set s i w) :=
  fun _ h => set_other _ _ _ _ (by omega)

end Keeps

/-- Lowering uses one physical stack per register, including register zero.
    Out-of-range names have a total fallback, which the bound rules out. -/
abbrev Reg (n : Nat) := Fin (n+1)

def index (n i : Nat) : Reg n := ⟨min i n, by omega⟩

def encode (n : Nat) (s : Mem) : Store (Reg n) := fun r => word (s r.val)

theorem read (s : Mem) {n i : Nat} (h : i ≤ n) :
    row (encode n s) 0 (index n i) = (s i).head? := by
  change word (s (min i n)) 0 = _
  rw [Nat.min_eq_left h]
  cases s i <;> rfl

def Value.plan {n : Nat} (r : Row (Reg n)) : Value → Op (Reg n)
  | .clear => .clear
  | .copy i => .copy (index n i)
  | .cons b i => .cons (some b) (index n i)
  | .drop i => .drop (index n i)
  | .pushTop i j => match r (index n i) with
    | none => .copy (index n j)
    | some b => .cons (some b) (index n j)

theorem pop_word (x : Bits) : Cells.pop (word x) = word x.tail := by
  cases x <;> rfl

theorem Value.plan_correct (s : Mem) (v : Value) {n : Nat} (h : v.high ≤ n) :
    (v.plan (row (encode n s) 0)).eval (encode n s) = word (v.eval s) := by
  cases v with
  | clear => exact word_nil.symm
  | copy i =>
    change word (s (min i n)) = word (s i)
    rw [Nat.min_eq_left (show i ≤ n from h)]
  | cons b i =>
    change Cells.push (some b) (word (s (min i n))) = word (b :: s i)
    rw [Nat.min_eq_left (show i ≤ n from h),word_cons]
  | drop i =>
    change Cells.pop (word (s (min i n))) = word (s i).tail
    rw [Nat.min_eq_left (show i ≤ n from h),pop_word]
  | pushTop i j =>
    have hi : i ≤ n := Nat.le_trans (Nat.le_max_left _ _) h
    have hj : j ≤ n := Nat.le_trans (Nat.le_max_right _ _) h
    simp only [plan,read s hi,Value.eval]
    cases (s i).head? <;> simp only [Op.eval,encode,index,Nat.min_eq_left hj,word_cons]

def writePlan {n : Nat} (i : Nat) (a : Value) (r : Row (Reg n)) : Plan (Reg n) :=
  fun j => if j.val = i then a.plan r else .copy j

theorem write_correct (s : Mem) (i : Nat) (a : Value) {n : Nat} (h : a.high ≤ n) :
    update (writePlan i a (row (encode n s) 0)) (encode n s) =
      encode n (set s i (a.eval s)) := by
  funext j
  change (if j.val = i then a.plan (row (encode n s) 0) else .copy j).eval (encode n s) =
    word (if j.val = i then a.eval s else s j.val)
  by_cases hj : j.val = i
  · rw [ite_eq_left hj,ite_eq_left hj]
    exact a.plan_correct s h
  · rw [ite_eq_right hj,ite_eq_right hj]; rfl

end PvsNP.Printer
