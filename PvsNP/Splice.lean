import PvsNP.Prefix

/-!
Sustitución de las respuestas de longitud ≤ N sin tocar el certificado.
La máquina ampliada usa exactamente el mismo alfabeto que la original.
-/

set_option autoImplicit false
namespace PvsNP.Splice

open Prefix (words code readState read_code)

inductive Phase (q n : Nat) where
  | original (s : Fin q)
  | probe (s : Fin ((words n).length + 1))
  | rewind

def states (q n : Nat) := q + (words n).length + 2

variable {q n : Nat}

def encode : Phase q n → Fin (states q n)
  | .original s => ⟨s.val, by unfold states; omega⟩
  | .probe s => ⟨q+s.val, by unfold states; omega⟩
  | .rewind => ⟨q+(words n).length+1, by unfold states; omega⟩

def decode (s : Fin (states q n)) : Phase q n :=
  if h : s.val < q then .original ⟨s.val, h⟩
  else if h' : s.val-q < (words n).length + 1 then .probe ⟨s.val-q, h'⟩
  else .rewind

@[simp] theorem decode_encode (p : Phase q n) : decode (encode p) = p := by
  cases p with
  | original s => simp [encode, decode, s.isLt]
  | probe s => simp [encode, decode, s.isLt]
  | rewind => simp [encode, decode, show ¬ q + (words n).length + 1 < q by omega,
      show ¬ q + (words n).length + 1 - q < (words n).length + 1 by omega]

def liftAction (n : Nat) : Action q → Action (states q n)
  | .halt b => .halt b
  | .step s b i j k => .step (encode (.original s)) b i j k

def transition (m : Machine) (n : Nat) (f : Bits → Bool)
    (p : Phase m.q n) (a b d : Symbol) : Action (states m.q n) :=
  match p with
  | .original s => liftAction n (m.transition s a b d)
  | .probe s =>
    let u := readState n s
    match a with
    | none => .halt (f u)
    | some bit =>
      if u.length < n then .step (encode (.probe (code n (u ++ [bit])))) d .right .stay .stay
      else .step (encode .rewind) d .left .stay .stay
  | .rewind =>
    match a with
    | none => .step (encode (.original m.start)) d .right .stay .stay
    | some _ => .step (encode .rewind) d .left .stay .stay

abbrev patch (m : Machine) (n : Nat) (f : Bits → Bool) : Machine where
  q := states m.q n
  start := encode (.probe (code n []))
  transition := fun s => transition m n f (decode s)

def embed (n : Nat) (c : Config q) : Config (states q n) :=
  { state := encode (.original c.state), input := c.input,
    cert := c.cert, head := c.head, work := c.work }

theorem simulate (m : Machine) (n : Nat) (f : Bits → Bool) (x w : Bits) (r : Nat)
    (c : Config m.q) :
    (patch m n f).run x w r (embed n c) = m.run x w r c := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    rw [Machine.run, Machine.run]
    simp only [embed, decode_encode, transition]
    cases m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | halt => rfl
    | step s b i j k => exact ih (c.advance s b i j k)

def init (p : Phase q n) (i : Int) : Config (states q n) :=
  { state := encode p, input := i }

theorem rewind (m : Machine) (n : Nat) (f : Bits → Bool) (x w : Bits)
    (i r : Nat) (le : i ≤ x.length) :
    (patch m n f).run x w (i+1+r) (init .rewind ((i : Int)-1)) = m.eval x w r := by
  induction i with
  | zero =>
    rw [show 0+1+r = r+1 by omega, Machine.run]
    simp only [init, decode_encode, transition]
    have h : load x (((0 : Nat) : Int)-1) = none := by simp [load]
    rw [h]
    simpa [Config.advance, Move.apply, embed, Machine.eval] using
      simulate m n f x w r { state := m.start }
  | succ i ih =>
    have hi : i < x.length := le
    have h : load x (i : Int) = some x[i] := by
      simp [load, show ¬ (i : Int) < 0 by omega, hi]
    rw [show i+1+1+r = i+1+r+1 by omega, Machine.run]
    simp only [init, decode_encode, transition]
    rw [show ((i+1 : Nat) : Int)-1 = i by omega, h]
    simpa [Config.advance, Move.apply, init] using ih (Nat.le_of_lt hi)

theorem probe (m : Machine) (n : Nat) (f : Bits → Bool) (u v w : Bits)
    (r : Nat) (hu : u.length ≤ n) :
    (patch m n f).run (u++v) w (2*n+2-u.length+r) (init (.probe (code n u)) u.length) =
      if (u++v).length ≤ n then some (f (u++v)) else m.eval (u++v) w r := by
  induction v generalizing u with
  | nil =>
    rw [show 2*n+2-u.length+r = 2*n+1-u.length+r+1 by omega, Machine.run]
    simp [init, transition, read_code hu, hu, load]
  | cons b v ih =>
    rw [show 2*n+2-u.length+r = 2*n+1-u.length+r+1 by omega, Machine.run]
    simp only [init, decode_encode, transition, load_append, read_code hu, List.head?_cons]
    by_cases lt : u.length < n
    · have cnt : 2*n+1-u.length+r = 2*n+2-(u ++ [b]).length+r := by simp
      have ih' := ih (u ++ [b]) (by simp; omega)
      rw [ite_eq_left lt, cnt]
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
        List.length_cons, List.length_nil, Int.natCast_add, Int.natCast_one] at ih' ⊢
      simpa [init, Config.advance, Move.apply] using ih'
    · have len : u.length = n := by omega
      have fail : ¬(u ++ b :: v).length ≤ n := by simp; omega
      rw [ite_eq_right lt, ite_eq_right fail, show 2*n+1-u.length+r = n+1+r by omega, len]
      simpa [init, Config.advance, Move.apply] using
        rewind m n f (u ++ b :: v) w n r (by simp; omega)

theorem eval (m : Machine) (n : Nat) (f : Bits → Bool) (x w : Bits) (r : Nat) :
    (patch m n f).eval x w (2*n+2+r) =
      if x.length ≤ n then some (f x) else m.eval x w r :=
  probe m n f [] x w r (Nat.zero_le _)

end PvsNP.Splice
