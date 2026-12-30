import PvsNP.Contexts.Alignment

/-!
A fixed-length name for a piece of length at most B. At each of
the first four possible alignments, record three fresh-start
signatures. Between alignments, record the leading run of ones
and whether the zero delimiter was reached inside the piece.
-/
set_option autoImplicit false
namespace PvsNP.Contexts
open CNF Sparse Cumulative CutCapacity

/-- The first run, whether a zero follows, and the remaining bits. -/
structure Front where
  count : Nat
  more : Bool
  rest : Bits

def front : Bits → Front
  | [] => ⟨0,false,[]⟩
  | false::xs => ⟨0,true,xs⟩
  | true::xs => let a := front xs; ⟨a.count+1,a.more,a.rest⟩

theorem front_shape (x : Bits) :
    x = if (front x).more then run (front x).count (front x).rest
        else List.replicate (front x).count true := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b with
    | false => rfl
    | true =>
      cases e : (front x).more <;>
        simp only [e,front,run,List.replicate_succ,List.cons_append,Bool.false_eq_true,
          ite_false,ite_true] at ih ⊢ <;> exact congrArg (true :: ·) ih

theorem front_bounds (x : Bits) :
    (front x).count ≤ x.length ∧ (front x).rest.length ≤ x.length := by
  induction x with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons b x ih =>
    cases b <;> simp only [front,List.length_cons] <;> omega

def pad (d : Nat) (x : Bits) := header (d-(x.length+1)) ++ x

theorem pad_length {d : Nat} {x : Bits} (lt : x.length < d) : (pad d x).length = d := by
  simp only [pad,header,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem pad_inj {d : Nat} {x y : Bits} (eq : pad d x = pad d y) : x = y :=
  (header_prefix eq).2

structure Book (B : Nat) where
  d : Nat
  f : Bits → Bits
  budget : d * (B+4).log2 ≤ 512*(B+4)
  size : ∀ x : Bits, x.length ≤ B+4 → (f x).length < d
  read : ∀ x y : Bits, x.length ≤ B+4 → y.length ≤ B+4 → f x = f y → Fresh x y

theorem book_exists (B : Nat) : Nonempty (Book B) := by
  obtain ⟨d,f,budget,cost,read⟩ := scanner_descriptions (B+4)
  exact ⟨⟨d,f,budget,cost,read⟩⟩

namespace Book
variable {B : Nat} (a : Book B)

def mode (x : Bits) :=
  pad a.d (a.f x) ++ (pad a.d (a.f (lead false x)) ++ pad a.d (a.f (lead true x)))

theorem lead_bound {x : Bits} (len : x.length ≤ B) (b : Bool) :
    (lead b x).length ≤ B+4 := by
  rw [lead,List.length_append,literal_length]
  simp; omega

theorem mode_size {x : Bits} (hx : x.length ≤ B) : (a.mode x).length = 3*a.d := by
  rw [mode,List.length_append,List.length_append,pad_length (a.size _ (by omega)),
    pad_length (a.size _ (lead_bound hx false)),pad_length (a.size _ (lead_bound hx true))]
  omega

theorem mode_read {x y : Bits} (hx : x.length ≤ B) (hy : y.length ≤ B)
    (eq : a.mode x = a.mode y) : Boundary x y := by
  unfold mode at eq
  have lx : x.length ≤ B+4 := by omega
  have ly : y.length ≤ B+4 := by omega
  have base := List.append_inj_left eq (by rw [pad_length (a.size x lx),pad_length (a.size y ly)])
  have rest := List.append_cancel_left (base ▸ eq)
  have neg := List.append_inj_left rest (by
    rw [pad_length (a.size _ (lead_bound hx false)),pad_length (a.size _ (lead_bound hy false))])
  have pos := List.append_cancel_left (neg ▸ rest)
  apply at_boundary (a.read x y lx ly (pad_inj base))
  intro b
  apply a.read _ _ (lead_bound hx b) (lead_bound hy b)
  cases b
  · exact pad_inj neg
  · exact pad_inj pos

def inspect : Nat → Bits → Bits
  | 0, x => a.mode x
  | d+1, x =>
    let u := front x
    a.mode x ++ u.more :: (field ((B+4).log2+1) u.count ++ inspect d u.rest)

theorem inspect_size {x : Bits} (hx : x.length ≤ B) (p : Nat) :
    (a.inspect p x).length = 3*a.d*(p+1) + ((B+4).log2+2)*p := by
  induction p generalizing x with
  | zero => simp [inspect,a.mode_size hx]
  | succ p ih =>
    have le := Nat.le_trans (front_bounds x).2 hx
    rw [inspect,List.length_append,a.mode_size hx,List.length_cons,List.length_append,
      field_length,ih le,Nat.mul_succ (3*a.d) (p+1),Nat.mul_succ ((B+4).log2+2)]
    omega

theorem inspect_read {x y : Bits} (hx : x.length ≤ B) (hy : y.length ≤ B)
    (p : Nat) (eq : a.inspect p x = a.inspect p y) : Chain p x y := by
  induction p generalizing x y with
  | zero =>
    intro e he
    obtain rfl : e = 0 := by omega
    exact a.mode_read hx hy eq
  | succ p ih =>
    rw [inspect,inspect] at eq
    have modes := List.append_inj_left eq (by rw [a.mode_size hx,a.mode_size hy])
    obtain ⟨tag,rest⟩ := List.cons.inj (List.append_cancel_left (modes ▸ eq))
    have size {z : Bits} (h : z.length ≤ B) : (front z).count < 2^((B+4).log2+1) :=
      Nat.lt_of_le_of_lt (by have := (front_bounds z).1; omega) Nat.lt_log2_self
    obtain ⟨count,tail⟩ := field_prefix (size hx) (size hy) rest
    have sub := ih (Nat.le_trans (front_bounds x).2 hx) (Nat.le_trans (front_bounds y).2 hy) tail
    intro e he
    cases e with
    | zero => exact a.mode_read hx hy modes
    | succ e =>
      have fx := front_shape x
      have fy := front_shape y
      rw [tag,count] at fx
      cases m : (front y).more with
      | false =>
        rw [m] at fx fy
        exact .inl (fx.trans fy.symm)
      | true =>
        rw [m] at fx fy
        exact .inr ⟨_,_,_,fx,fy,sub e (by omega)⟩

def cost := 3*a.d*4 + ((B+4).log2+2)*3

theorem code_length {x : Bits} (hx : x.length ≤ B) :
    (a.inspect 3 x).length = a.cost := a.inspect_size hx 3

theorem code_prefix {x y r s : Bits} (hx : x.length ≤ B) (hy : y.length ≤ B)
    (eq : a.inspect 3 x ++ r = a.inspect 3 y ++ s) : Equivalent x y ∧ r = s := by
  have names := List.append_inj_left eq (by rw [a.code_length hx,a.code_length hy])
  exact ⟨(chain_across (a.inspect_read hx hy 3 names)).equivalent,
    List.append_cancel_left (names ▸ eq)⟩

end Book
end PvsNP.Contexts
