import PvsNP.Tree.Deterministic.Machine

/-! Invariantes de la cinta. La expresión h − 2|s| es el origen fijo
    de la consulta cuando la pila lógica contiene s. -/
set_option autoImplicit false
namespace PvsNP.Tree.Deterministic

def history (q : Bits) : Bits → Bits
  | [] => []
  | _ :: s => agrees q s :: history q s

structure Layout (t : Tape) (h : Int) (q s : Bits) : Prop where
  data : ∀ k : Nat, t (h - 2 * (s.length : Int) + 2*k) = q[k]?
  flags : ∀ k : Nat, t (h - 1 - 2*(k : Int)) = (history q s)[k]?

variable {t : Tape} {h : Int} {q s : Bits}

theorem Layout.here (a : Layout t h q s) : t h = q[s.length]? := by
  simpa [show h - 2 * (s.length : Int) + 2*s.length = h by omega] using a.data s.length

theorem Layout.push (a : Layout t h q s) (b : Bool) :
    Layout (writeAt t (h+1) (agrees q s)) (h+1+1) q (b :: s) := by
  constructor
  · intro k
    have e : h+1+1 - 2 * ((b :: s).length : Int) + 2*k =
        h - 2 * (s.length : Int) + 2*k := by simp; omega
    have ne : h - 2 * (s.length : Int) + 2*k ≠ h + 1 := by omega
    rw [e, writeAt, ite_eq_right ne, a.data]
  · intro k
    cases k with
    | zero => simp [writeAt, history]
    | succ k =>
      have e : h+1+1-1-2*((k+1 : Nat) : Int) = h-1-2*k := by omega
      have ne : h-1-2*(k : Int) ≠ h+1 := by omega
      rw [e, writeAt, ite_eq_right ne, a.flags, history, List.getElem?_cons_succ]

theorem Layout.empty (a : Layout t h q []) : t (h-1) = none := by
  simpa [history] using a.flags 0

theorem Layout.parent {b : Bool} (a : Layout t h q (b :: s)) :
    t (h-1) = some (agrees q s) := by
  simpa [history] using a.flags 0

theorem Layout.pop {b : Bool} (a : Layout t h q (b :: s)) :
    Layout t (h-1-1) q s := by
  constructor
  · intro k
    rw [show h-1-1-2*(s.length : Int)+2*k =
          h-2*((b :: s).length : Int)+2*k by simp; omega]
    exact a.data k
  · intro k
    rw [show h-1-1-1-2*(k : Int) = h-1-2*((k+1 : Nat) : Int) by omega]
    exact a.flags (k+1)

/-- Al copiar de derecha a izquierda, quedan libres todas las celdas
    hasta la primera celda a la derecha del cabezal, incluida. -/
structure Copied (t : Tape) (h : Int) (q : Bits) : Prop where
  clear : ∀ i : Int, i ≤ h + 1 → t i = none
  data : ∀ k : Nat, t (h + 2 + 2*k) = q[k]?

theorem blank : Copied (fun _ => none) 0 [] :=
  ⟨fun _ _ => rfl, fun k => by simp⟩

theorem Copied.add (a : Copied t h q) (b : Bool) :
    Copied (writeAt t h b) (h-1-1) (b :: q) := by
  constructor
  · intro i hi
    rw [writeAt, ite_eq_right (by omega), a.clear i (by omega)]
  · intro k
    cases k with
    | zero =>
      rw [writeAt, ite_eq_left (by omega)]
      rfl
    | succ k =>
      have e : h-1-1+2+2*((k+1 : Nat) : Int) = h+2+2*k := by omega
      rw [e, writeAt, ite_eq_right (by omega), a.data, List.getElem?_cons_succ]

theorem Copied.root (a : Copied t h q) : Layout t (h+1+1) q [] := by
  constructor
  · intro k
    rw [show h+1+1-2*(([] : Bits).length : Int)+2*k = h+2+2*k by simp; omega]
    exact a.data k
  · intro k
    rw [a.clear _ (by omega)]
    simp [history]

end PvsNP.Tree.Deterministic
