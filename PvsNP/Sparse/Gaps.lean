import PvsNP.Trimmed.Deletion

/-!
A prefix code for a sequence of tape symbols. Pay one tag bit,
a value bit and a Rice code for the run of blanks before each
nonblank. The decoder knows the window length, so the trailing
blanks cost only the end marker.
-/
set_option autoImplicit false
namespace PvsNP.Sparse
open Cumulative

/-- Low bits first. Decoding needs only the stated width. -/
def field : Nat → Nat → Bits
  | 0, _ => []
  | h+1, n => decide (n%2 = 1) :: field h (n/2)

@[simp] theorem field_length (h n : Nat) : (field h n).length = h := by
  induction h generalizing n <;> simp_all [field]

theorem field_inj {h a b : Nat} (ha : a < 2^h) (hb : b < 2^h)
    (eq : field h a = field h b) : a = b := by
  induction h generalizing a b with
  | zero => simp at ha hb; omega
  | succ h ih =>
    rw [Nat.pow_succ] at ha hb
    simp only [field,List.cons.injEq,decide_eq_decide] at eq
    have := ih (a := a/2) (b := b/2) (by omega) (by omega) eq.2
    omega

theorem field_prefix {h a b : Nat} {x y : Bits} (ha : a < 2^h) (hb : b < 2^h)
    (eq : field h a ++ x = field h b ++ y) : a = b ∧ x = y := by
  have first := List.append_inj_left eq (by simp)
  exact ⟨field_inj ha hb first,List.append_cancel_left (first ▸ eq)⟩

def rice (h n : Nat) : Bits := header (n / 2^h) ++ field h (n % 2^h)

theorem rice_length (h n : Nat) : (rice h n).length = n/2^h + 1 + h := by
  simp [rice,header]
  omega

theorem rice_prefix {h a b : Nat} {x y : Bits}
    (eq : rice h a ++ x = rice h b ++ y) : a = b ∧ x = y := by
  rw [rice,rice,List.append_assoc,List.append_assoc] at eq
  obtain ⟨high,e⟩ := header_prefix eq
  obtain ⟨low,tail⟩ := field_prefix (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.mod_lt _ (Nat.two_pow_pos _)) e
  exact ⟨by rw [←Nat.div_add_mod a (2^h),high,low,Nat.div_add_mod],tail⟩

abbrev Runs := List (Nat × Bool)

def runs : Nat → List Symbol → Runs
  | _, [] => []
  | g, none :: xs => runs (g+1) xs
  | g, some v :: xs => (g,v) :: runs 0 xs

def expand : Runs → List Symbol
  | [] => []
  | (g,v) :: zs => List.replicate g none ++ some v :: expand zs

theorem padding (xs : List Symbol) (g : Nat) :
    ∃ n, expand (runs g xs) ++ List.replicate n none = List.replicate g none ++ xs := by
  induction xs generalizing g with
  | nil => exact ⟨g,by simp [runs,expand]⟩
  | cons a xs ih =>
    cases a with
    | none =>
      obtain ⟨n,h⟩ := ih (g+1)
      refine ⟨n,?_⟩
      rw [runs,h,List.replicate_succ',List.append_assoc,List.singleton_append]
    | some v =>
      obtain ⟨n,h⟩ := ih 0
      simp only [List.replicate_zero,List.nil_append] at h
      exact ⟨n,by simp only [runs,expand,List.append_assoc,List.cons_append,h]⟩

theorem runs_inj {xs ys : List Symbol} (len : xs.length = ys.length)
    (eq : runs 0 xs = runs 0 ys) : xs = ys := by
  obtain ⟨a,ha⟩ := padding xs 0
  obtain ⟨b,hb⟩ := padding ys 0
  simp only [List.replicate_zero,List.nil_append,eq] at ha hb
  have same : a = b := by
    have la := congrArg List.length ha
    have lb := congrArg List.length hb
    simp only [List.length_append,List.length_replicate] at la lb
    omega
  exact ha.symm.trans (by rw [same,hb])

theorem runs_trailing (xs : List Symbol) (g n : Nat) :
    runs g (xs ++ List.replicate n none) = runs g xs := by
  induction xs generalizing g with
  | nil =>
    simp only [List.nil_append,runs]
    induction n generalizing g with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,runs,ih]
  | cons a xs ih =>
    cases a <;> simp [runs,ih]

theorem runs_count (xs : List Symbol) (g : Nat) :
    (runs g xs).length = (xs.filter Option.isSome).length := by
  induction xs generalizing g with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [runs,ih]

def pack (h : Nat) : Runs → Bits
  | [] => [false]
  | (g,b) :: zs => true :: b :: (rice h g ++ pack h zs)

theorem pack_prefix {h : Nat} {zs ws : Runs} {x y : Bits}
    (eq : pack h zs ++ x = pack h ws ++ y) : zs = ws ∧ x = y := by
  induction zs generalizing ws with
  | nil =>
    cases ws with
    | nil => simpa [pack] using eq
    | cons a ws => cases a; simp [pack] at eq
  | cons a zs ih =>
    obtain ⟨g,v⟩ := a
    cases ws with
    | nil => simp [pack] at eq
    | cons b ws =>
      obtain ⟨f,w⟩ := b
      simp only [pack,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at eq
      obtain ⟨rfl,tail⟩ := rice_prefix eq.2
      obtain ⟨rfl,rfl⟩ := ih tail
      rw [eq.1]
      exact ⟨rfl,rfl⟩

theorem pack_bound (h : Nat) (zs : Runs) :
    (pack h zs).length ≤ 1 + (h+3)*zs.length + (expand zs).length / 2^h := by
  induction zs with
  | nil => simp [pack,expand]
  | cons a zs ih =>
    obtain ⟨g,v⟩ := a
    have est : g/2^h + (expand zs).length/2^h ≤ (g+((expand zs).length+1))/2^h := by
      apply Nat.le_trans _ (Nat.div_le_div_right (by omega : g+(expand zs).length ≤ _))
      rw [Nat.add_div (Nat.two_pow_pos _)]
      omega
    simp only [pack,List.length_cons,List.length_append,rice_length,expand,
      List.length_replicate,Nat.mul_succ]
    omega

theorem encode_bound (h : Nat) (xs : List Symbol) :
    (pack h (runs 0 xs)).length ≤ 1 + (h+3)*(runs 0 xs).length + xs.length / 2^h := by
  apply Nat.le_trans (pack_bound _ _)
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  obtain ⟨n,e⟩ := padding xs 0
  have := congrArg List.length e
  simp at this
  omega

end PvsNP.Sparse
