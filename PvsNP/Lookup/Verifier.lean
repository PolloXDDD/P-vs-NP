import PvsNP.Prefix

/-!
Un verificador de diccionarios sobre bits. La cinta del certificado elige
un registro. Primero damos la semántica de una pila, luego probamos que
una máquina del proyecto la implementa en una transición por bit.
-/

set_option autoImplicit false
namespace PvsNP.Lookup

inductive Phase where
  | seek | save | locked
  | seekBit | saveBit | lockedBit
  | seekMark | saveMark | lockedMark
  | checkBits
  deriving DecidableEq, Repr

open Phase

def encode : Phase → Fin 10
  | seek => 0 | save => 1 | locked => 2
  | seekBit => 3 | saveBit => 4 | lockedBit => 5
  | seekMark => 6 | saveMark => 7 | lockedMark => 8
  | checkBits => 9

def decode : Fin 10 → Phase
  | 0 => seek | 1 => save | 2 => locked
  | 3 => seekBit | 4 => saveBit | 5 => lockedBit
  | 6 => seekMark | 7 => saveMark | 8 => lockedMark
  | _ => checkBits

@[simp] theorem decode_encode (p : Phase) : decode (encode p) = p := by cases p <;> rfl

inductive Command where
  | go (p : Phase)
  | push (b : Bool)
  | beginCompare
  | pop
  | reject

/-- 0b codifica un dato, 10 abre un registro y 11 introduce la consulta. -/
def command (p : Phase) (b : Bool) (w d : Symbol) : Command :=
  match p with
  | seek => .go (if b then seekMark else seekBit)
  | save => .go (if b then saveMark else saveBit)
  | locked => .go (if b then lockedMark else lockedBit)
  | seekBit => .go seek
  | saveBit => .push b
  | lockedBit => .go locked
  | seekMark =>
    if b then .reject else .go (if w == some true then save else seek)
  | saveMark | lockedMark => if b then .beginCompare else .go locked
  | checkBits => if d == some b then .pop else .reject

def finish (p : Phase) (d : Symbol) : Bool := p == checkBits && d == none

def restCert (p : Phase) (w : Bits) : Bits := if p = seekMark then w.tail else w

def scan (p : Phase) (w stack : Bits) : Bits → Bool
  | [] => finish p stack.head?
  | b :: xs =>
    match command p b w.head? stack.head? with
    | .go t => scan t (restCert p w) stack xs
    | .push a => scan save (restCert p w) (a :: stack) xs
    | .beginCompare => scan checkBits (restCert p w) stack xs
    | .pop => scan checkBits (restCert p w) stack.tail xs
    | .reject => false

def certMove (p : Phase) : Move := if p = seekMark then .right else .stay

def instruction (p : Phase) : Command → Action 10
  | .go t => .step (encode t) none .right (certMove p) .stay
  | .push a => .step (encode save) (some a) .right (certMove p) .right
  | .beginCompare | .pop => .step (encode checkBits) none .right (certMove p) .left
  | .reject => .halt false

abbrev verifier : Machine where
  q := 10
  start := encode seek
  transition := fun s a w d =>
    let p := decode s
    match a with
    | none => .halt (finish p d)
    | some b => instruction p (command p b w d)

/-- Contenido de una cinta a partir de su cabezal, hacia la derecha. -/
def Reads (t : Tape) (i : Int) (xs : Bits) : Prop :=
  ∀ j : Nat, t (i + (j : Int)) = xs[j]?

theorem reads_load (xs : Bits) : Reads (load xs) 0 xs := by
  intro j
  simp [load, show ¬ (j : Int) < 0 by omega]

theorem Reads.head {t : Tape} {i : Int} {xs : Bits} (h : Reads t i xs) :
    t i = xs.head? := by simpa [List.head?_eq_getElem?] using h 0

theorem Reads.tail {t : Tape} {i : Int} {xs : Bits} (h : Reads t i xs) :
    Reads t (i + 1) xs.tail := by
  intro j
  rw [show i + 1 + (j : Int) = i + ((j + 1 : Nat) : Int) by omega, h]
  cases xs <;> simp

theorem Reads.cert {t : Tape} {i : Int} {xs : Bits} (h : Reads t i xs) (p : Phase) :
    Reads t ((certMove p).apply i) (restCert p xs) := by
  by_cases hp : p = seekMark
  · subst p; exact h.tail
  · simpa [certMove, restCert, hp, Move.apply] using h

/-- En escritura el cabezal apunta a la primera celda libre. En comparación
    apunta a la cima y se desplaza hacia la izquierda. -/
def Stores (c : Config 10) (p : Phase) (xs : Bits) : Prop :=
  ∀ j : Nat, c.work (c.head - (if p = checkBits then 0 else 1) - (j : Int)) = xs[j]?

variable {c : Config 10} {p : Phase} {xs : Bits}

theorem Stores.top (h : Stores c checkBits xs) : c.work c.head = xs.head? := by
  simpa [List.head?_eq_getElem?] using h 0

theorem Stores.keep (h : Stores c p xs) (hp : p ≠ checkBits)
    {t : Phase} (ht : t ≠ checkBits) :
    Stores (c.advance (encode t) none .right (certMove p) .stay) t xs := by
  intro j
  have ne : c.head - 1 - (j : Int) ≠ c.head := by omega
  simpa [Config.advance, Move.apply, hp, ht, ne] using h j

theorem Stores.push (h : Stores c p xs) (hp : p ≠ checkBits) (b : Bool) :
    Stores (c.advance (encode save) (some b) .right (certMove p) .right) save (b :: xs) := by
  intro j
  cases j with
  | zero => simp [Config.advance, Move.apply]
  | succ j =>
    have e : c.head + 1 - 1 - ((j + 1 : Nat) : Int) = c.head - 1 - j := by omega
    have ne : c.head - 1 - (j : Int) ≠ c.head := by omega
    simpa only [Config.advance, Move.apply, show save ≠ checkBits by decide, ite_false,
      e, ne, List.getElem?_cons_succ] using (show c.work (c.head - 1 - (j : Int)) = xs[j]?
        by simpa [hp] using h j)

theorem Stores.start (h : Stores c p xs) (hp : p ≠ checkBits) :
    Stores (c.advance (encode checkBits) none .right (certMove p) .left) checkBits xs := by
  intro j
  have ne : c.head - 1 - (j : Int) ≠ c.head := by omega
  simpa [Config.advance, Move.apply, hp, ne] using h j

theorem Stores.pop (h : Stores c checkBits xs) :
    Stores (c.advance (encode checkBits) none .right (certMove checkBits) .left) checkBits xs.tail := by
  intro j
  have ne : c.head - 1 - (j : Int) ≠ c.head := by omega
  have e : c.head - ((j + 1 : Nat) : Int) = c.head - 1 - j := by omega
  have old := h (j + 1)
  simp only [ite_true, Int.sub_zero, e] at old
  cases xs <;> simpa [Config.advance, Move.apply, ne] using old


theorem command_top {b : Bool} {w : Symbol} (h : Stores c p xs) :
    command p b w (c.work c.head) = command p b w xs.head? := by
  cases p <;> first | rfl | rw [h.top]

theorem finish_top (h : Stores c p xs) : finish p (c.work c.head) = finish p xs.head? := by
  cases p <;> first | rfl | rw [h.top]

def Legal (p : Phase) : Command → Prop
  | .go t => p ≠ checkBits ∧ t ≠ checkBits
  | .push _ | .beginCompare => p ≠ checkBits
  | .pop => p = checkBits
  | .reject => True

theorem command_legal (p : Phase) (b : Bool) (w d : Symbol) :
    Legal p (command p b w d) := by
  cases p <;> cases b <;> simp only [command, Bool.false_eq_true, ite_true, ite_false] <;>
    (try split) <;> simp [Legal]

theorem run_scan (input cert : Bits) (x : Bits) (w stack : Bits) (t : Phase) (a : Config 10)
    (hs : a.state = encode t) (hi : Reads (load input) a.input x)
    (hw : Reads (load cert) a.cert w) (hd : Stores a t stack) :
    verifier.run input cert (x.length + 1) a = some (scan t w stack x) := by
  induction x generalizing a t w stack with
  | nil =>
    rw [Machine.run, hi.head, hs, scan]
    simp only [List.head?_nil, decode_encode, finish_top hd]
  | cons b xs ih =>
    rw [Machine.run, hi.head, hw.head, hs, scan]
    simp only [List.head?_cons, decode_encode, command_top hd]
    have good := command_legal t b w.head? stack.head?
    have inext : Reads (load input) (a.input + 1) xs := hi.tail
    have wnext := hw.cert t
    cases he : command t b w.head? stack.head? with
    | reject => rfl
    | go s =>
      rw [he] at good
      exact ih _ _ _ _ rfl inext wnext (hd.keep good.1 good.2)
    | push d =>
      rw [he] at good
      exact ih _ _ _ _ rfl inext wnext (hd.push good d)
    | beginCompare =>
      rw [he] at good
      exact ih _ _ _ _ rfl inext wnext (hd.start good)
    | pop =>
      rw [he] at good
      change t = checkBits at good
      subst t
      exact ih _ _ _ _ rfl inext wnext hd.pop

theorem eval_scan (x w : Bits) :
    verifier.eval x w (x.length + 1) = some (scan seek w [] x) :=
  run_scan x w x w [] seek { state := encode seek } rfl (reads_load x) (reads_load w)
    (by intro j; simp)

theorem eval_long (x w : Bits) :
    verifier.eval x w (linear.atSize (x.length + w.length)) = some (scan seek w [] x) := by
  rw [linear_at]
  exact verifier.run_mono x w (n := x.length + 1) (by omega) _ _ (eval_scan x w)

/-- En palabras arbitrarias el analizador fija la semántica. En entradas
    de diccionario probaremos la especificación independiente de consulta. -/
def language : Language := fun x =>
  ∃ w : Bits, w.length ≤ x.length ∧ scan seek w [] x = true

def certSize : Bound := ⟨1, 1⟩

/-- Si sobran bits de certificado tras leer toda la entrada, son irrelevantes.
    Un certificado corto termina en blanco, interpretado como no elegir. -/
theorem scan_take (x : Bits) (t : Phase) (w stack : Bits) (n : Nat)
    (h : x.length ≤ n) : scan t (w.take n) stack x = scan t w stack x := by
  induction x generalizing n t w stack with
  | nil => rfl
  | cons b xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [scan, scan]
      have head : (w.take (n + 1)).head? = w.head? := by cases w <;> rfl
      rw [head]
      have tail : ∃ j, xs.length ≤ j ∧
          restCert t (w.take (n+1)) = (restCert t w).take j := by
        by_cases ht : t = seekMark
        · refine ⟨n, Nat.le_of_succ_le_succ h, ?_⟩
          subst t
          cases w <;> simp [restCert]
        · exact ⟨n+1, by simp at h; omega, by simp [restCert, ht]⟩
      obtain ⟨j, hj, he⟩ := tail
      rw [he]
      split <;> first | rfl | exact ih _ _ _ _ hj

theorem verifies : Verifies verifier linear certSize language := by
  refine ⟨fun x w => ⟨_, eval_long x w⟩, fun x => ?_⟩
  constructor
  · rintro ⟨w, hw, yes⟩
    exact ⟨w, by simpa [certSize, Bound.atSize] using Nat.le_succ_of_le hw,
      by rw [eval_long, yes]⟩
  · rintro ⟨w, _, yes⟩
    refine ⟨w.take x.length, by simp [Nat.min_le_left], ?_⟩
    rw [scan_take _ _ _ _ _ (Nat.le_refl _)]
    exact Option.some.inj ((eval_long x w).symm.trans yes)

theorem in_np : InNP language := ⟨certSize, verifier, linear, verifies⟩

end PvsNP.Lookup
