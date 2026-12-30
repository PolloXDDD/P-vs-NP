import PvsNP.Printer.Arithmetic

/-! Branches, unary comparisons, and finite or varying ranges. -/
set_option autoImplicit false
namespace PvsNP.Printer
variable {X : Type} {Γ : Context X}

def Flag (Γ : Context X) (f : X → Bool) : Prop := Build Γ (fun x => [f x])

namespace Flag
variable {a b : X → Bool} {P : X → Prop} [DecidablePred P]

theorem bit (h : Flag Γ a) : Build Γ (fun x => [a x]) := h

theorem congr (h : Flag Γ a) (e : ∀ x, a x = b x) : Flag Γ b := by rwa [← funext e]

theorem const (b : Bool) : Flag Γ (fun _ => b) := Build.const [b]

theorem select {f g : X → Bits} (h : Flag Γ a) (hf : Build Γ f) (hg : Build Γ g) :
    Build Γ (fun x => if a x then f x else g x) :=
  (h.bit.choose (some true) hf hg).congr fun x => by cases a x <;> simp

theorem ite {f g : X → Bits} (h : Flag Γ (fun x => decide (P x)))
    (hf : Build Γ f) (hg : Build Γ g) :
    Build Γ (fun x => if P x then f x else g x) :=
  (h.select hf hg).congr fun _ => by simp

theorem selectNum {f g : X → Nat} (h : Flag Γ a) (hf : Number Γ f) (hg : Number Γ g) :
    Number Γ (fun x => if a x then f x else g x) :=
  (h.select hf.word hg.word).congr fun x => by dsimp only; cases a x <;> rfl

theorem chooseNum {f g : X → Nat} (h : Flag Γ (fun x => decide (P x)))
    (hf : Number Γ f) (hg : Number Γ g) :
    Number Γ (fun x => if P x then f x else g x) :=
  (h.selectNum hf hg).congr fun _ => by simp

theorem not (h : Flag Γ a) : Flag Γ (fun x => !a x) :=
  (h.select (Build.const [false]) (Build.const [true])).congr fun x => by dsimp only; cases a x <;> rfl

theorem and (ha : Flag Γ a) (hb : Flag Γ b) : Flag Γ (fun x => a x && b x) :=
  (ha.select hb.bit (Build.const [false])).congr fun x => by dsimp only; cases a x <;> rfl

theorem or (ha : Flag Γ a) (hb : Flag Γ b) : Flag Γ (fun x => a x || b x) :=
  (ha.select (Build.const [true]) hb.bit).congr fun x => by dsimp only; cases a x <;> rfl

theorem up (h : Flag Γ a) (n : X → Nat) : Flag (Γ.extend n) (fun y => a y.1) :=
  h.bit.up n

end Flag

theorem Build.test {w : X → Bits} (h : Build Γ w) (z : Symbol) :
    Flag Γ (fun x => decide ((w x).head? = z)) :=
  (h.choose z (const [true]) (const [false])).congr fun x => by
    by_cases e : (w x).head? = z <;> simp [e]

theorem Build.atIndex {w : X → Bits} {a : X → Nat} (h : Build Γ w)
    (ha : Number Γ a) (z : Symbol) : Flag Γ (fun x => decide ((w x)[a x]? = z)) :=
  ((h.drop ha.word).test z).congr fun _ => by simp

namespace Number
variable {a b : X → Nat}

theorem le (ha : Number Γ a) (hb : Number Γ b) : Flag Γ (fun x => decide (a x ≤ b x)) :=
  ((ha.sub hb).word.test none).congr fun _ => by
    simp [unary,List.replicate_eq_nil_iff,Nat.sub_eq_zero_iff_le]

theorem lt (ha : Number Γ a) (hb : Number Γ b) : Flag Γ (fun x => decide (a x < b x)) :=
  ha.succ.le hb

theorem eq (ha : Number Γ a) (hb : Number Γ b) : Flag Γ (fun x => decide (a x = b x)) :=
  ((ha.le hb).and (hb.le ha)).congr fun x => by
    by_cases e : a x = b x
    · simp [e]
    · simp [e] <;> omega

theorem finEq {n : X → Nat} {i j : ∀ x, Fin (n x)}
    (hi : Number Γ (fun x => (i x).val)) (hj : Number Γ (fun x => (j x).val)) :
    Flag Γ (fun x => decide (i x = j x)) :=
  (hi.eq hj).congr fun _ => by simp [Fin.ext_iff]

end Number

theorem Build.fixed {A : Type} (as : List A) (f : X → A → Bits)
    (h : ∀ a, Build Γ (fun x => f x a)) : Build Γ (fun x => as.flatMap (f x)) := by
  induction as with
  | nil => exact const []
  | cons a as ih => exact (h a).append ih

/-- The verifier's joint certificate and time horizon can be computed
    inside the same register language used to print the clauses. -/
theorem verifier_horizon (p b : Bound) :
    Number input (fun x => p.atSize (x.length + b.atSize x.length)) :=
  (Build.raw.length.add (Build.raw.length.bound b)).bound p

end PvsNP.Printer
