import PvsNP.Printer.Control
import PvsNP.Reduction

/-!
Read the input, execute a compiled register program and halt with its
output. The loading phase reverses the input, so a verified reversal
transducer is composed at the front.
-/
set_option autoImplicit false
namespace PvsNP.Printer
open Simulation Simulation.Stacks PolyBounds

def initial (x : Bits) : Mem := set (fun _ => []) 0 x

abbrev State (c : Code) := Unit ⊕ Option c.Label

def loader (n : Nat) (b : Bool) : Plan (Reg n) :=
  fun j => if j.val = 0 then .cons (some b) j else .clear

theorem load_cons (n : Nat) (x : Bits) (b : Bool) :
    update (loader n b) (encode n (initial x)) = encode n (initial (b::x)) := by
  funext j
  by_cases h : j.val = 0
  · simp [update,loader,h,Op.eval,encode,initial]
  · simp [update,loader,Op.eval,encode,initial,set,h]

def exec (c : Code) (n : Nat) : Program (State c) (Reg n) where
  start := .inl ()
  table
    | .inl _, some b, _ => .inr (.inl (),.right,loader n b)
    | .inl _, none, _ => .inr (.inr (some c.entry),.stay,Op.copy)
    | .inr none, _, _ => .inl true
    | .inr (some q), _, r =>
      let d := c.dispatch (fun l => .inr (some l)) (.inr none : State c) q r
      .inr (d.1,.stay,d.2)

theorem inside_exec (c : Code) (n : Nat) :
    c.Inside (exec c n) (fun l => .inr (some l)) (.inr none) := fun _ _ _ => rfl

theorem load_input (c : Code) (n : Nat) (xs ys : Bits) (k : Nat) :
    (exec c n).finish (xs++ys) (ys.length+1+k) (.inl ()) xs.length (encode n (initial xs.reverse)) =
    (exec c n).finish (xs++ys) k (.inr (some c.entry)) (xs++ys).length
      (encode n (initial (xs++ys).reverse)) := by
  induction ys generalizing xs with
  | nil =>
    rw [List.length_nil,Nat.one_add,Program.finish,word_load]
    simp [exec, word, Move.apply,copy_update]
  | cons b ys ih =>
    rw [List.length_cons,Nat.succ_add,Program.finish,word_load]
    have e : word (xs ++ b::ys) xs.length = some b := by simp [word]
    rw [e]
    simp only [exec,Move.apply,load_cons]
    have r := ih (xs++[b])
    simp only [List.append_assoc,List.singleton_append,List.reverse_append,List.reverse_singleton,
      List.length_append,List.length_singleton,Int.natCast_add,Int.natCast_one] at r
    simpa only [exec,List.reverse_append,List.length_append,List.length_cons,Int.natCast_add,Int.natCast_one] using r

theorem run_input {c : Code} {n : Nat} (h : c.high ≤ n) (x : Bits) (k : Nat) (t : Mem)
    (run : Runs c (initial x.reverse) t k) :
    (exec c n).finish x (x.length+1+(k+1)) (exec c n).start 0 (zero _) =
      some (encode n t) := by
  have e : zero (Reg n) = encode n (initial []) := by
    funext j
    simp [zero,encode,initial,set]
  have r := load_input c n [] x (k+1)
  simp only [List.nil_append,List.length_nil,List.reverse_nil,Int.natCast_zero] at r
  rw [e]
  exact r.trans (run.compile h _ _ _ (inside_exec c n) x x.length 1 _ rfl)

/-- A source program with an input-length clock and a fixed output register. -/
def Printable (f : Bits → Bits) : Prop :=
  ∃ (c : Code) (out : Nat) (time : Nat → Nat), Poly time ∧
    ∀ x, ∃ t, Runs c (initial x) t (time x.length) ∧ t out = f x

theorem Printable.polyMap {f : Bits → Bits} (h : Printable f) : PolyMap f := by
  obtain ⟨c,out,time,ht,prog⟩ := h
  let n := max c.high out
  have hrev : PolyMap (f ∘ List.reverse) := by
    obtain ⟨p,hp⟩ := add (add identity (const 1)) (add ht (const 1))
    refine ⟨State c,Reg n,inferInstance,inferInstance,exec c n,index n out,p,fun x => ?_⟩
    obtain ⟨t,run,eq⟩ := prog x.reverse
    rw [List.length_reverse] at run
    refine ⟨encode n t,(exec c n).finish_mono x (hp x.length) _ _ _
      (run_input (Nat.le_max_left _ _) _ _ _ run),?_⟩
    change word (t (min out n)) = word (f x.reverse)
    rw [Nat.min_eq_left (show out ≤ n from Nat.le_max_right _ _),eq]
  have e : (f ∘ List.reverse) ∘ List.reverse = f := by funext x; simp
  exact e ▸ hrev.comp PolyMap.reverse

end PvsNP.Printer
