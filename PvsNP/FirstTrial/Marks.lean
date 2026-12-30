import PvsNP.Simulation.Wide

/-!
A small, kernel-checked finite lemma about work-head marks. It only
enumerates writes and work moves, with no input lengths or machine tables.
-/
set_option autoImplicit false
namespace PvsNP.FirstTrial
open Simulation Simulation.Cells

abbrev Edit := Symbol × Move
structure Paper where
  left : Cells Symbol
  right : Cells Symbol

def clean : Paper := ⟨fun _ => none,fun _ => none⟩

def Paper.top (p : Paper) := p.right 0

def paint (p : Paper) (e : Edit) : Paper :=
  match e.2 with
  | .left => ⟨pop p.left,push (p.left 0) (push e.1 (pop p.right))⟩
  | .stay => ⟨p.left,push e.1 (pop p.right)⟩
  | .right => ⟨push e.1 p.left,pop p.right⟩

/-- Work seen after 1, 10, 100, 1000, 10000 and the second positive
    path 11, 110, 1100, 11000. The last five fields record the other
    prefixes 0, 01, 00, 001, 0010 with the edit for a one on blank. -/
structure Marks where
  a : Symbol
  b : Symbol
  c : Symbol
  d : Symbol
  e : Symbol
  u : Symbol
  v : Symbol
  w : Symbol
  y : Symbol
  first : Symbol
  one : Symbol
  two : Symbol
  three : Symbol
  four : Symbol

def zero (z : Symbol → Edit) (p : Paper) : Paper := paint p (z p.top)

def marks (z : Symbol → Edit) (onBlank onMark : Edit) : Marks :=
  let a := paint clean onBlank
  let b := zero z a
  let c := zero z b
  let d := zero z c
  let u := paint a (if a.top = none then onBlank else onMark)
  let v := zero z u
  let w := zero z v
  let p := zero z clean
  let r := zero z p
  let t := paint r onBlank
  ⟨a.top,b.top,c.top,d.top,(zero z d).top,u.top,v.top,w.top,(zero z w).top,
    p.top,(paint p onBlank).top,r.top,t.top,(zero z t).top⟩

def forced (r : Marks) (s : Symbol) : Bool :=
  s == r.a || s == r.b || s == r.c || s == r.u || s == r.v

def rejects (r : Marks) (s : Symbol) : Bool :=
  s == r.b || s == r.c || s == r.d || s == r.u || s == r.v || s == r.w ||
  (forced r none && r.first == none && s == r.one)

def allSymbols (p : Symbol → Bool) : Bool := p none && p (some false) && p (some true)

/-- At least one of three conflicts is unavoidable. The first two are
    conflicting decisions at an end marker. The last compares 10000
    with 00100 just before the final zero. -/
def conflict (r : Marks) : Bool :=
  (forced r r.d && rejects r r.e) ||
  (forced r r.w && rejects r r.y) ||
  (forced r none && forced r r.first && r.two == none && forced r r.three &&
   r.four == r.d && allSymbols (rejects r) && allSymbols (fun s => forced r s || s == r.d))

def everyEdit (p : Edit → Bool) : Bool :=
  Control.symbols.all fun s => Control.moves.all fun d => p (s,d)

theorem everyEdit_spec {p : Edit → Bool} (h : everyEdit p = true) (e : Edit) : p e = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h e.1 (Control.mem_symbols _)) e.2 (Control.mem_moves _)

def tab (x y z : Edit) : Symbol → Edit
  | none => x
  | some false => y
  | some true => z

def check (a : Edit) : Bool :=
  everyEdit fun x => everyEdit fun y => everyEdit fun z =>
    if (paint clean a).top = none then conflict (marks (tab x y z) a a)
    else everyEdit fun b => conflict (marks (tab x y z) a b)

set_option maxHeartbeats 2000000 in
theorem finite_check : everyEdit check = true := by decide +kernel

theorem conflict_marks (z : Symbol → Edit) (a b : Edit) :
    conflict (marks z a b) = true := by
  have h := everyEdit_spec (everyEdit_spec (everyEdit_spec (everyEdit_spec finite_check a)
    (z none)) (z (some false))) (z (some true))
  have eq : tab (z none) (z (some false)) (z (some true)) = z := by
    funext i
    rcases i with _ | (_|_) <;> rfl
  rw [eq] at h
  split at h
  · rename_i top
    simpa only [marks,top,ite_true] using h
  · exact everyEdit_spec h b

end PvsNP.FirstTrial
