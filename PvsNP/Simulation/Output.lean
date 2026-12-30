import PvsNP.Simulation.Sweep

/-!
A stack transducer leaves the answer in a designated register on halting.
Its time already bounds the output length. Printing and accepting are
separate interpretations of the same finite transition table.
-/
set_option autoImplicit false
namespace PvsNP.Simulation.Stacks
open Cells
variable {Q R S : Type}

def word (x : Bits) : Word := fun n => x[n]?

@[simp] theorem word_nil : word [] = empty := by
  funext n
  simp [word,empty]

@[simp] theorem word_cons (b : Bool) (x : Bits) : word (b::x) = push (some b) (word x) := by
  funext n
  cases n <;> rfl

theorem word_load (x : Bits) (n : Nat) : load x n = word x n := by simp [load,word,show ¬ (n : Int) < 0 by omega]

def Op.rename (f : R → S) : Op R → Op S
  | .clear => .clear
  | .copy r => .copy (f r)
  | .cons b r => .cons b (f r)
  | .drop r => .drop (f r)

theorem Op.eval_rename (f : R → S) (t : Store S) (o : Op R) :
    (o.rename f).eval t = o.eval (t ∘ f) := by cases o <;> rfl

namespace Program

def finish (m : Program Q R) (x : Bits) : Nat → Q → Int → Store R → Option (Store R)
  | 0, _, _, _ => none
  | n+1,q,i,s =>
    match m.table q (load x i) (row s 0) with
    | .inl _ => some s
    | .inr (u,d,p) => m.finish x n u (d.apply i) (update p s)

def Prints (m : Program Q R) (out : R) (f : Bits → Bits) (p : Bound) : Prop :=
  ∀ x, ∃ s, m.finish x (p.atSize x.length) m.start 0 (zero R) = some s ∧ s out = word (f x)

theorem finish_mono (m : Program Q R) (x : Bits) {n t : Nat} (h : n ≤ t)
    (q : Q) (i : Int) (s : Store R) {v : Store R} (r : m.finish x n q i s = some v) :
    m.finish x t q i s = some v := by
  induction n generalizing t q i s with
  | zero => simp [finish] at r
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [finish] at r ⊢
      split at r
      · exact r
      · exact ih (Nat.le_of_succ_le_succ h) _ _ _ r

theorem finish_fits (m : Program Q R) (x : Bits) (n : Nat) (q : Q) (i : Int)
    (s : Store R) (a : Nat) (h : Fits s a) {v : Store R}
    (r : m.finish x n q i s = some v) : Fits v (a+n) := by
  induction n generalizing q i s a with
  | zero => simp [finish] at r
  | succ n ih =>
    rw [finish] at r
    split at r
    · cases r
      exact fun d hd => h d (by omega)
    · rw [show a+(n+1) = a+1+n by omega]
      exact ih _ _ _ _ (h.update _) r

theorem Prints.size {m : Program Q R} {out : R} {f : Bits → Bits} {p : Bound}
    (h : m.Prints out f p) (x : Bits) : (f x).length ≤ p.atSize x.length := by
  obtain ⟨s,hs,ho⟩ := h x
  have fits := m.finish_fits _ _ _ _ _ _ (zero_fits R) hs
  have e := congrFun (fits (p.atSize x.length) (by omega)) out
  change s out _ = none at e
  rw [ho] at e
  exact List.getElem?_eq_none_iff.mp e

end Program

/-- Both the finite table and the output register are uniform in the input. -/
def PolyMap (f : Bits → Bits) : Prop :=
  ∃ (Q R : Type) (_ : Listed Q) (_ : Listed R) (m : Program Q R) (out : R) (p : Bound),
    m.Prints out f p

theorem PolyMap.size {f : Bits → Bits} (h : PolyMap f) :
    ∃ p : Bound, ∀ x, (f x).length ≤ p.atSize x.length := by
  obtain ⟨_,_,_,_,_,_,p,hp⟩ := h
  exact ⟨p,hp.size⟩

end PvsNP.Simulation.Stacks
