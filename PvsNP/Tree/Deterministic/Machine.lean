import PvsNP.Tree.Deterministic.Semantics

/-!
Primera pasada en busca del delimitador. Se copia la consulta hacia la
izquierda en celdas alternas, se rebobina la entrada y se recorre el árbol.
Las celdas intermedias guardan un bit de coincidencia por nivel.
-/
set_option autoImplicit false
namespace PvsNP.Tree.Deterministic

inductive Pass where
  | start | zero | one | push | back | label

inductive State where
  | beginInput | firstZero | firstOne | skip | lastBit
  | copy | gap | rewind
  | replay (ok : Bool) (p : Pass)
  | store (parent child : Bool)
  | restore

open State

def number : State → Fin 25
  | beginInput => 0 | firstZero => 1 | firstOne => 2 | skip => 3 | lastBit => 4
  | copy => 5 | gap => 6 | rewind => 7
  | replay false .start => 8 | replay false .zero => 9 | replay false .one => 10
  | replay false .push => 11 | replay false .back => 12 | replay false .label => 13
  | replay true .start => 14 | replay true .zero => 15 | replay true .one => 16
  | replay true .push => 17 | replay true .back => 18 | replay true .label => 19
  | store false false => 20 | store false true => 21
  | store true false => 22 | store true true => 23 | restore => 24

def name : Fin 25 → State
  | 0 => beginInput | 1 => firstZero | 2 => firstOne | 3 => skip | 4 => lastBit
  | 5 => copy | 6 => gap | 7 => rewind
  | 8 => replay false .start | 9 => replay false .zero | 10 => replay false .one
  | 11 => replay false .push | 12 => replay false .back | 13 => replay false .label
  | 14 => replay true .start | 15 => replay true .zero | 16 => replay true .one
  | 17 => replay true .push | 18 => replay true .back | 19 => replay true .label
  | 20 => store false false | 21 => store false true
  | 22 => store true false | 23 => store true true | _ => restore

@[simp] theorem name_number (s : State) : name (number s) = s := by
  cases s with
  | replay b p => cases b <;> cases p <;> rfl
  | store a b => cases a <;> cases b <;> rfl
  | _ => rfl

inductive Micro where
  | done (b : Bool)
  | move (s : State) (input work : Move)
  | write (s : State) (input work : Move) (v : Bool)

def delta (s : State) (a d : Symbol) : Micro :=
  match s with
  | copy => match a with
    | some b => .write gap .right .left b
    | none => .move rewind .left .right
  | gap => .move copy .stay .left
  | rewind => match a with
    | some _ => .move rewind .left .stay
    | none => .move (replay true .start) .right .right
  | store old ok => .write (replay ok .start) .stay .right old
  | restore => match d with
    | none => .move (replay true .start) .stay .right
    | some old => .move (replay old .start) .stay .left
  | st =>
    match a with
    | none => .done false
    | some b =>
      match st with
      | beginInput => .move (if b then firstOne else firstZero) .right .stay
      | firstZero => .move skip .right .stay
      | firstOne => .move (if b then lastBit else skip) .right .stay
      | skip => .move beginInput .right .stay
      | lastBit => .move copy .right .stay
      | replay ok .start => .move (replay ok (if b then .one else .zero)) .right .stay
      | replay ok .zero => .move (replay ok (if b then .back else .push)) .right .stay
      | replay ok .one => if b then .done false else .move (replay ok .label) .right .stay
      | replay ok .push => .move (store ok (ok && d == some b)) .right .right
      | replay _ .back => .move restore .right .left
      | replay ok .label =>
        if b && ok && d == none then .done true else .move (replay ok .start) .right .stay
      | _ => .done false

def action (d : Symbol) : Micro → Action 25
  | .done b => .halt b
  | .move t i j => .step (number t) d i .stay j
  | .write t i j b => .step (number t) (some b) i .stay j

abbrev machine : Machine where
  q := 25
  start := number beginInput
  transition := fun s a _ d => action d (delta (name s) a d)

def run (x : Bits) (s : State) (i h : Int) (t : Tape) (n : Nat) : Option Bool :=
  machine.run x [] n { state := number s, input := i, head := h, work := t }

def writeAt (t : Tape) (h : Int) (b : Bool) : Tape :=
  fun j => if j = h then some b else t j

def proceed (x : Bits) (i h : Int) (t : Tape) (n : Nat) : Micro → Option Bool
  | .done b => some b
  | .move s u v => run x s (u.apply i) (v.apply h) t n
  | .write s u v b => run x s (u.apply i) (v.apply h) (writeAt t h b) n

/-- Una instrucción del intérprete corresponde exactamente a una transición. -/
theorem run_succ (x : Bits) (s : State) (i h : Int) (t : Tape) (n : Nat) :
    run x s i h t (n+1) = proceed x i h t n (delta s (load x i) (t h)) := by
  unfold run
  rw [Machine.run]
  simp only [name_number]
  cases delta s (load x i) (t h) with
  | done => rfl
  | write => rfl
  | move =>
    have same : (fun j => if j = h then t h else t j) = t := by
      funext j; split <;> simp_all
    simp only [action, Config.advance, Move.apply, same, proceed, run]

end PvsNP.Tree.Deterministic
