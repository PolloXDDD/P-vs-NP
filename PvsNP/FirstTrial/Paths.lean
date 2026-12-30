import PvsNP.FirstTrial.Marks
import PvsNP.Locality

/-!
A negative prefix of length t and a positive extension must be
distinguished by query t+1. The input head therefore moves right at
each of the first t steps. The ignored certificate tape is blank.
-/
set_option autoImplicit false
namespace PvsNP.FirstTrial
open Locality Simulation.Cells

def entry (m : Machine) (a s : Symbol) : Action m.q :=
  m.transition m.start a none s

def edit (m : Machine) (a : Bool) (s : Symbol) : Edit :=
  match entry m (some a) s with
  | .halt _ => (none,.stay)
  | .step _ u _ _ k => (u,k)

def Right (m : Machine) (a : Bool) (s : Symbol) : Prop :=
  ∃ q u j k, entry m (some a) s = .step q u .right j k

def EndAt (m : Machine) (s : Symbol) (b : Bool) : Prop := entry m none s = .halt b

def next (m : Machine) (a : Bool) (p : Paper) := paint p (edit m a p.top)

def view {q : Nat} (c : Config q) : Paper :=
  ⟨fun n => c.work (c.head-1-(n:Int)),fun n => c.work (c.head+(n:Int))⟩

theorem view_top {q : Nat} (c : Config q) : (view c).top = c.work c.head := by
  simp [view,Paper.top]

theorem view_advance {q : Nat} (c : Config q) (s : Fin q) (u : Symbol) (i j k : Move) :
    view (c.advance s u i j k) = paint (view c) (u,k) := by
  cases k <;> simp only [view,Config.advance,paint,Move.apply]
  all_goals
    congr 1 <;> funext l <;> cases l with
    | zero => split <;> first | omega | rfl | (simp only [pop]; congr 1; omega)
    | succ l => cases l <;> split <;> first | omega | rfl | (dsimp only [push,pop]; congr 1; omega)

def Travels (m : Machine) : Paper → Bits → Prop
  | _, [] => True
  | p, a::xs => Right m a p.top ∧ Travels m (next m a p) xs

def finish (m : Machine) : Paper → Bits → Paper
  | p, [] => p
  | p, a::xs => finish m (next m a p) xs

theorem only_state {m : Machine} (hm : m.q ≤ 1) (q : Fin m.q) : q = m.start := by
  apply Fin.ext
  omega

theorem read_next (u v : Bits) (a : Bool) :
    load (u ++ a::v) (u.length : Int) = some a := by
  simp [load,show ¬ (u.length : Int) < 0 by omega]

theorem query {m : Machine} (hm : m.q ≤ 1) (c : Config m.q) (x : Bits) (a : Symbol)
    (h : load x c.input = a) :
    m.transition c.state (load x c.input) (load [] c.cert) (c.work c.head) =
      entry m a (view c).top := by
  rw [only_state hm c.state, h, view_top, show load [] c.cert = none by simp [load]]
  rfl

theorem quick_cut {m : Machine} (hm : m.q ≤ 1) (u x : Bits) (c d : Config m.q)
    (start : c.input = u.length) (stop : d.input = (u++x).length)
    (cutEq : cut m (u++x) x.length c = .live d) : Travels m (view c) x := by
  induction x generalizing u c with
  | nil => exact True.intro
  | cons a xs ih =>
    have rd : load (u++a::xs) c.input = some a := by rw [start,read_next]
    rw [List.length_cons,cut,query hm c _ _ rd] at cutEq
    cases act : entry m (some a) (view c).top with
    | halt b => rw [act] at cutEq; cases cutEq
    | step q z i j k =>
      rw [act] at cutEq
      change cut m _ xs.length (c.advance q z i j k) = .live d at cutEq
      have bound := (cut_range m _ _ _ _ cutEq).2
      simp only [Config.advance,start] at bound
      simp only [List.length_append,List.length_cons,Int.natCast_add,Int.natCast_one] at stop
      have right : i = .right := by cases i <;> simp [Move.apply] at bound ⊢ <;> omega
      subst i
      refine ⟨⟨q,z,j,k,act⟩,?_⟩
      have e : next m a (view c) = view (c.advance q z .right j k) := by
        rw [view_advance]
        simp [next,edit,act]
      rw [e]
      apply ih (u++[a])
      · simp [Config.advance,Move.apply,start]
      · simp [stop]
      · simpa using cutEq

theorem forced_path {m : Machine} (hm : m.q ≤ 1) (x z : Bits)
    (no : m.eval x [] (x.length+1) = some false)
    (yes : m.eval (x++z) [] (x.length+2) = some true) : Travels m clean x := by
  have h := eval_append m x [] 1
  rw [List.append_nil,no] at h
  rw [eval_append] at yes
  cases e : afterPrefix m x with
  | halt b =>
    rw [e] at h yes
    simp [resume] at h yes
    simp_all
  | live d =>
    rw [e] at h yes
    have bound := (cut_range m x x.length {state:=m.start} d e).2
    simp only [Int.zero_add] at bound
    have reached : d.input = x.length := by
      apply Classical.byContradiction
      intro ne
      simp only [resume] at h yes
      rw [Machine.run] at h yes
      rw [load_before _ _ _ (by omega)] at yes
      split at h
      · simp_all
      · simp [Machine.run] at h
    exact quick_cut hm [] x {state:=m.start} d rfl reached e

end PvsNP.FirstTrial
