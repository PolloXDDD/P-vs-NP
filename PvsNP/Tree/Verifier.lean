import PvsNP.Lookup.Dictionary

/-!
El prefijo contiene instrucciones de tres bits para recorrer un árbol.
Cada hoja puede congelar la ruta en la cinta de trabajo. Tras el
delimitador, la máquina compara esa ruta con la consulta.
-/
set_option autoImplicit false
namespace PvsNP.Tree
open Lookup (Reads reads_load)

inductive Stage where
  | start | branch | special | descend | ascend | leaf | delimiter
  deriving DecidableEq, Repr

open Stage

inductive Mode where
  | read (frozen : Bool) (stage : Stage)
  | check

def encode : Mode → Fin 15
  | .read false start => 0 | .read false branch => 1 | .read false special => 2
  | .read false descend => 3 | .read false ascend => 4
  | .read false leaf => 5 | .read false delimiter => 6
  | .read true start => 7 | .read true branch => 8 | .read true special => 9
  | .read true descend => 10 | .read true ascend => 11
  | .read true leaf => 12 | .read true delimiter => 13
  | .check => 14

def decode : Fin 15 → Mode
  | 0 => .read false start | 1 => .read false branch | 2 => .read false special
  | 3 => .read false descend | 4 => .read false ascend
  | 5 => .read false leaf | 6 => .read false delimiter
  | 7 => .read true start | 8 => .read true branch | 9 => .read true special
  | 10 => .read true descend | 11 => .read true ascend
  | 12 => .read true leaf | 13 => .read true delimiter
  | _ => .check

@[simp] theorem decode_encode (m : Mode) : decode (encode m) = m := by
  cases m with
  | check => rfl
  | read f s => cases f <;> cases s <;> rfl

inductive Op where
  | keep (f : Bool) (s : Stage)
  | push (b : Bool)
  | pop
  | choose (f : Bool)
  | test
  | reject

def op (f : Bool) (s : Stage) (b : Bool) (w : Symbol) : Op :=
  match s with
  | start => .keep f (if b then special else branch)
  | branch => .keep f (if b then ascend else descend)
  | special => .keep f (if b then delimiter else leaf)
  | descend => if f then .keep true start else .push b
  | ascend => if f then .keep true start else .pop
  | leaf => .choose (f || (b && w == some true))
  | delimiter => if f then .test else .reject

def scan (f : Bool) (s : Stage) (w stack : Bits) : Bits → Bool
  | [] => false
  | b :: xs =>
    match op f s b w.head? with
    | .keep g t => scan g t w stack xs
    | .push a => scan false start w (a :: stack) xs
    | .pop => scan false start w stack.tail xs
    | .choose g => scan g start w.tail stack xs
    | .test => stack == xs
    | .reject => false

def action : Op → Action 15
  | .keep g t => .step (encode (.read g t)) none .right .stay .stay
  | .push b => .step (encode (.read false start)) (some b) .right .stay .right
  | .pop => .step (encode (.read false start)) none .right .stay .left
  | .choose g => .step (encode (.read g start)) none .right .right .stay
  | .test => .step (encode .check) none .right .stay .left
  | .reject => .halt false

def step (m : Mode) (a w d : Symbol) : Action 15 :=
  match m, a with
  | .read _ _, none => .halt false
  | .read f s, some b => action (op f s b w)
  | .check, none => .halt (d == none)
  | .check, some b => if d == some b then .step (encode .check) none .right .stay .left
    else .halt false

abbrev verifier : Machine where
  q := 15
  start := encode (.read false start)
  transition := fun s => step (decode s)

/-- La cima está a distancia 1 en lectura y a distancia 0 en comparación. -/
def Stack (c : Config 15) (offset : Int) (xs : Bits) : Prop :=
  ∀ j : Nat, c.work (c.head - offset - (j : Int)) = xs[j]?

variable {c : Config 15} {xs : Bits}

theorem Stack.top (h : Stack c 0 xs) : c.work c.head = xs.head? := by
  simpa [List.head?_eq_getElem?] using h 0

theorem Stack.keep (h : Stack c 1 xs) (s : Fin 15) (d : Move) :
    Stack (c.advance s none .right d .stay) 1 xs := by
  intro j
  have ne : c.head - 1 - (j : Int) ≠ c.head := by omega
  simpa [Config.advance, Move.apply, ne] using h j

theorem Stack.push (h : Stack c 1 xs) (s : Fin 15) (b : Bool) :
    Stack (c.advance s (some b) .right .stay .right) 1 (b :: xs) := by
  intro j
  cases j with
  | zero => simp [Config.advance, Move.apply]
  | succ j =>
    have e : c.head + 1 - 1 - ((j + 1 : Nat) : Int) = c.head - 1 - j := by omega
    have ne : c.head - 1 - (j : Int) ≠ c.head := by omega
    simpa only [Config.advance, Move.apply, e, ne, ite_false, List.getElem?_cons_succ] using h j

theorem Stack.pop {i : Int} (h : Stack c i xs) (hi : 0 ≤ i) (s : Fin 15) :
    Stack (c.advance s none .right .stay .left) i xs.tail := by
  intro j
  have ne : c.head - 1 - i - (j : Int) ≠ c.head := by omega
  have e : c.head - i - ((j + 1 : Nat) : Int) = c.head - 1 - i - j := by omega
  have old := h (j + 1)
  rw [e] at old
  cases xs <;> simpa [Config.advance, Move.apply, ne] using old

theorem Stack.test (h : Stack c 1 xs) (s : Fin 15) :
    Stack (c.advance s none .right .stay .left) 0 xs := by
  intro j
  have ne : c.head - 1 - (j : Int) ≠ c.head := by omega
  simpa [Config.advance, Move.apply, ne] using h j

theorem check_run (input cert : Bits) (x stack : Bits) (a : Config 15)
    (state : a.state = encode .check) (hi : Reads (load input) a.input x)
    (hs : Stack a 0 stack) :
    verifier.run input cert (x.length + 1) a = some (stack == x) := by
  induction x generalizing stack a with
  | nil =>
    rw [Machine.run, hi.head, state, hs.top]
    cases stack <;> rfl
  | cons b x ih =>
    rw [Machine.run, hi.head, state, hs.top]
    cases stack with
    | nil => rfl
    | cons d ds =>
      by_cases e : d = b
      · subst d
        have next := ih ds _ rfl hi.tail (hs.pop (by decide) (encode .check))
        simpa [step] using next
      · simp [step, e]


theorem run_scan (input cert x w stack : Bits) (f : Bool) (s : Stage) (a : Config 15)
    (state : a.state = encode (.read f s)) (hi : Reads (load input) a.input x)
    (hw : Reads (load cert) a.cert w) (hs : Stack a 1 stack) :
    verifier.run input cert (x.length + 1) a = some (scan f s w stack x) := by
  induction x generalizing w stack f s a with
  | nil =>
    rw [Machine.run, state, hi.head, scan]
    simp only [List.head?_nil, decode_encode, step]
  | cons b x ih =>
    rw [Machine.run, state, hi.head, hw.head, scan]
    simp only [List.head?_cons, decode_encode, step]
    have next : Reads (load input) (a.input + 1) x := hi.tail
    cases op f s b w.head? with
    | keep g t => exact ih _ _ _ _ _ rfl next hw (hs.keep _ .stay)
    | push v => exact ih _ _ _ _ _ rfl next hw (hs.push _ v)
    | pop => exact ih _ _ _ _ _ rfl next hw (hs.pop (by decide) _)
    | choose g => exact ih _ _ _ _ _ rfl next hw.tail (hs.keep _ .right)
    | test => exact check_run _ _ _ _ _ rfl next (hs.test _)
    | reject => rfl

theorem eval_scan (x w : Bits) :
    verifier.eval x w (x.length + 1) = some (scan false start w [] x) :=
  run_scan x w x w [] false start { state := verifier.start } rfl (reads_load x)
    (reads_load w) (by intro j; simp)

theorem eval_long (x w : Bits) :
    verifier.eval x w (linear.atSize (x.length + w.length)) = some (scan false start w [] x) := by
  rw [linear_at]
  exact verifier.run_mono x w (n := x.length + 1) (by omega) _ _ (eval_scan x w)

theorem scan_take (x : Bits) (f : Bool) (s : Stage) (w stack : Bits) (n : Nat)
    (h : x.length ≤ n) : scan f s (w.take n) stack x = scan f s w stack x := by
  induction x generalizing n f s w stack with
  | nil => rfl
  | cons b xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [scan, scan]
      have head : (w.take (n + 1)).head? = w.head? := by cases w <;> rfl
      have tail : (w.take (n + 1)).tail = w.tail.take n := by cases w <;> simp
      have le : xs.length ≤ n := Nat.le_of_succ_le_succ h
      rw [head, tail]
      split <;> first | rfl | exact ih _ _ _ _ _ le | exact ih _ _ _ _ _ (Nat.le_succ_of_le le)

def language : Language := fun x => ∃ w : Bits, scan false start w [] x = true

theorem verifies : Verifies verifier linear linear language := by
  refine ⟨fun x w => ⟨_, eval_long x w⟩, fun x => ?_⟩
  constructor
  · rintro ⟨w, yes⟩
    refine ⟨w.take x.length, ?_, ?_⟩
    · rw [linear_at, List.length_take]; omega
    · rw [eval_long, scan_take _ _ _ _ _ _ (Nat.le_refl _), yes]
  · rintro ⟨w, _, yes⟩
    exact ⟨w, Option.some.inj ((eval_long x w).symm.trans yes)⟩

theorem in_np : InNP language := ⟨linear, verifier, linear, verifies⟩

end PvsNP.Tree
