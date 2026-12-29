import PvsNP.ComputeCNF

/-!
Closure of the project's concrete bounds c(n+1)^k under polynomial-sized
output composition. These are size bounds, not machine-time claims.
-/
set_option autoImplicit false
namespace PvsNP.PolyBounds
open ComputeCNF
open CNF (LanguageOfCNF)

/-- Positive-offset polynomial majorants in exactly the original Bound type. -/
def Poly (f : Nat → Nat) : Prop := ∃ b : Bound, ∀ n, f n ≤ b.atSize n

theorem const (c : Nat) : Poly (fun _ => c) :=
  ⟨⟨c,0⟩,fun n => by simp [Bound.atSize]⟩

theorem identity : Poly (fun n => n) :=
  ⟨⟨1,1⟩,fun n => by simp [Bound.atSize]⟩

theorem ofBound (b : Bound) : Poly b.atSize := ⟨b,fun _ => Nat.le_refl _⟩

theorem add {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f n+g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨⟨p.c+q.c,p.k+q.k⟩,fun n => ?_⟩
  have hp' := Nat.le_trans (hp n) (Nat.mul_le_mul_left p.c
    (Nat.pow_le_pow_right (Nat.succ_pos n) (show p.k ≤ p.k+q.k by omega)))
  have hq' := Nat.le_trans (hq n) (Nat.mul_le_mul_left q.c
    (Nat.pow_le_pow_right (Nat.succ_pos n) (show q.k ≤ p.k+q.k by omega)))
  unfold Bound.atSize at *
  simp only [Nat.add_mul]
  simp only [Nat.succ_eq_add_one] at hp' hq'
  omega

theorem mul {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f n*g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨⟨p.c*q.c,p.k+q.k⟩,fun n => ?_⟩
  have h := Nat.mul_le_mul (hp n) (hq n)
  unfold Bound.atSize at *
  calc
    f n*g n ≤ (p.c*(n+1)^p.k)*(q.c*(n+1)^q.k) := h
    _ = p.c*q.c*((n+1)^p.k*(n+1)^q.k) := by ac_rfl
    _ = p.c*q.c*(n+1)^(p.k+q.k) := by rw [Nat.pow_add]

theorem comp {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => f (g n)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨⟨p.c*(q.c+1)^p.k,q.k*p.k⟩,fun n => ?_⟩
  have one : 1 ≤ (n+1)^q.k := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h : g n+1 ≤ (q.c+1)*(n+1)^q.k := by
    have hq' := hq n
    unfold Bound.atSize at hq'
    rw [Nat.add_mul,Nat.one_mul]
    omega
  unfold Bound.atSize at *
  calc
    f (g n) ≤ p.c*(g n+1)^p.k := hp _
    _ ≤ p.c*((q.c+1)*(n+1)^q.k)^p.k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = p.c*(q.c+1)^p.k*(n+1)^(q.k*p.k) := by
      rw [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]

/-- A small expression language gives a structural proof of polynomiality
    without any reflective algebra tactic or axiomatic complexity oracle. -/
inductive Expr where
  | var
  | c (n : Nat)
  | plus (a b : Expr)
  | times (a b : Expr)

def Expr.eval : Expr → Nat → Nat
  | .var,n => n
  | .c k,_ => k
  | .plus a b,n => a.eval n+b.eval n
  | .times a b,n => a.eval n*b.eval n

theorem expr_poly (e : Expr) : Poly e.eval := by
  induction e with
  | var => exact identity
  | c n => exact const n
  | plus a b ha hb => exact add ha hb
  | times a b ha hb => exact mul ha hb

local infixl:65 " +ₑ " => Expr.plus
local infixl:70 " *ₑ " => Expr.times
local notation "C" => Expr.c
local notation "V" => Expr.var

def codeExpr (q : Nat) : Expr :=
  let w := C 2 *ₑ V +ₑ C 1
  let d := C q +ₑ C 6 *ₑ w +ₑ C 3
  let cases := C 2 +ₑ C q *ₑ (w *ₑ (w *ₑ (w *ₑ C 27)))
  let tc := (V +ₑ C 1) *ₑ (C q *ₑ C q +ₑ C 3 *ₑ w *ₑ w +ₑ C 10 *ₑ w +ₑ C 14) +ₑ
    V *ₑ (cases *ₑ (C 2 *ₑ d)) +ₑ d +ₑ C 1
  let tl := (V +ₑ C 1) *ₑ (C q +ₑ C 2 *ₑ C q *ₑ C q +ₑ C 6 *ₑ w *ₑ w +ₑ C 24 *ₑ w +ₑ C 21) +ₑ
    V *ₑ (C 10 *ₑ (cases *ₑ (C 2 *ₑ d))) +ₑ d +ₑ C 1
  let c := C 21 *ₑ w +ₑ (V +ₑ C 2) *ₑ (V +ₑ C 2) +ₑ C 1 +ₑ (V +ₑ C 2) *ₑ w +ₑ tc
  let l := C 43 *ₑ w +ₑ (V +ₑ C 2) +ₑ C 2 *ₑ (V +ₑ C 2) *ₑ (V +ₑ C 2) +ₑ
    (V +ₑ C 2) *ₑ (C 2 *ₑ w) +ₑ tl
  (C 2 *ₑ l +ₑ C 4) *ₑ l +ₑ c

theorem codeExpr_exact (q T : Nat) : (codeExpr q).eval T = codeSize q T := rfl

theorem codeSize_poly (q : Nat) : Poly (codeSize q) :=
  expr_poly (codeExpr q)

/-- A polynomial bound on the output bit length for every input of an
    arbitrary polynomially clocked verifier. -/
theorem verifierCode_size (m : Machine) (p b : Bound) :
    ∃ d : Bound, ∀ x : Bits, (verifierCode m p b x).length ≤ d.atSize x.length := by
  have htime : Poly (fun n => p.atSize (n+b.atSize n)) :=
    comp (ofBound p) (add identity (ofBound b))
  obtain ⟨d,hd⟩ := comp (codeSize_poly m.q) htime
  refine ⟨d,fun x => ?_⟩
  exact Nat.le_trans (code_size_bound _ _ _ _) (hd x.length)

/-- Each language in the project's NP has a specific executable map to
    the concrete SAT language, with a polynomial output-length bound.
    The map's time in the project's Turing-machine transition model has
    not yet been proved. This statement deliberately does not assert a
    polynomial-time reduction without that additional obligation. -/
theorem every_np_size_reduction (L : Language) (h : InNP L) :
    ∃ (m : Machine) (p b d : Bound),
      (∀ x, LanguageOfCNF (verifierCode m p b x) ↔ L x) ∧
      (∀ x, (verifierCode m p b x).length ≤ d.atSize x.length) := by
  obtain ⟨b,m,p,v⟩ := h
  obtain ⟨d,hd⟩ := verifierCode_size m p b
  exact ⟨m,p,b,d,verifierCode_correct v,hd⟩

end PvsNP.PolyBounds
