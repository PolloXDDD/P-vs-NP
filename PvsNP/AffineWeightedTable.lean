import PvsNP.AffineWeightedLevel
import PvsNP.AffineAdaptiveLevels

/-! Bottom-up sharing of canonical weighted rows, with exact scalar
transport to every Bonferroni order. No expansion of weights. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Union.Weighted
open Frontier (State scalar compact)

def wlist (n : Nat) (es : Events) (i : Nat) : Nat → List State
  | 0 => []
  | d+1 => wlevel n es i::wlist n es (i+1) d

def extend (n : Nat) (s : Space) (prev : State) : List State → List State
  | [] => []
  | cs::rest => compact (restrictW n s prev++cs)::extend n s cs rest

theorem extend_exact (n : Nat) (s : Space) (es : Events) (i d : Nat) :
    extend n s (wlevel n es i) (wlist n es (i+1) d)=wlist n (s::es) (i+1) d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    change compact (restrictW n s (wlevel n es i)++wlevel n es (i+1)) ::
      extend n s (wlevel n es (i+1)) (wlist n es (i+1+1) d)=_
    rw [ih]
    rfl

def table (n depth : Nat) : Events → List State
  | [] => List.replicate depth []
  | s::es =>
    match table n depth es with
    | [] => []
    | first::rest => compact ((s,1)::first)::extend n s first rest

theorem wlist_empty (n i d : Nat) : wlist n [] i d=List.replicate d [] := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [wlist,wlevel,List.replicate_succ,ih]

theorem table_exact (n depth : Nat) (es : Events) : table n depth es=wlist n es 0 depth := by
  induction es with
  | nil => exact (wlist_empty n 0 depth).symm
  | cons s es ih =>
    rw [table,ih]
    cases depth with
    | zero => rfl
    | succ d =>
      change compact ((s,1)::wlevel n es 0)::extend n s (wlevel n es 0) (wlist n es 1 d)=_
      rw [extend_exact]
      rfl

theorem mass_zero (es : Events) : Union.mass es=0 ↔ es=[] := by
  cases es with
  | nil => simp [Union.mass]
  | cons s es =>
    have p : 0<(2:Nat)^s.key.free := Nat.two_pow_pos _
    simp only [Union.mass,List.map_cons,List.sum_cons,List.cons_ne_nil,iff_false]
    omega

theorem scalar_zero {n k : Nat} {es : Events} (he : Union.Valid n es) :
    (scalar (wlevel n es k)==0)=(level n es k).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,List.isEmpty_iff,wlevel_scalar he]
  constructor
  · intro e
    apply (mass_zero _).mp
    change (↑(Union.mass (level n es k)):Int)=0 at e
    omega
  · intro e
    simp [e,Union.mass]

theorem wlist_take (n : Nat) (es : Events) (i d : Nat) :
    (wlist n es i (d+1)).take d=wlist n es i d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    change wlevel n es i::(wlist n es (i+1) (d+1)).take d=_
    rw [ih]
    rfl

theorem wlist_last (n : Nat) (es : Events) (i d : Nat) :
    (wlist n es i (d+1))[d]?=some (wlevel n es (i+d)) := by
  induction d generalizing i with
  | zero => simp [wlist]
  | succ d ih =>
    change (wlist n es (i+1) (d+1))[d]?=_
    rw [ih]
    congr 2
    omega

def collect (k : Nat) (p : Nat × Nat) : List State → Nat × Nat
  | [] => p
  | row::rest => collect (k+1) (addLevelMass k p.1 p.2 (scalar row).toNat) rest

theorem collect_exact {n : Nat} {es : Events} (he : Union.Valid n es) (k d : Nat) :
    collect k (positiveMass n es k,negativeMass n es k) (wlist n es k d)=
      (positiveMass n es (k+d),negativeMass n es (k+d)) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [wlist,collect,wlevel_scalar he]
    change collect (k+1) (addLevelMass k (positiveMass n es k) (negativeMass n es k) (Union.mass (level n es k))) (wlist n es (k+1) d)=_
    rw [add_level_mass_exact,ih]
    have e : k+1+d=k+(d+1) := by omega
    rw [e]

def summary (n k : Nat) (es : Events) : (Nat × Nat) × Bool :=
  let t := table n (k+1) es
  (collect 0 (0,0) (t.take k),scalar (t[k]?.getD [])==0)

theorem summary_exact {n k : Nat} {es : Events} (he : Union.Valid n es) :
    summary n k es=((positiveMass n es k,negativeMass n es k),(level n es k).isEmpty) := by
  unfold summary
  rw [table_exact]
  dsimp only
  rw [wlist_take,wlist_last,Nat.zero_add]
  change (collect 0 (positiveMass n es 0,negativeMass n es 0) (wlist n es 0 k),
    scalar (wlevel n es k)==0)=_
  rw [collect_exact he,scalar_zero he,Nat.zero_add]

def test (n k : Nat) (p : Problem) : Option Bool :=
  let s := summary n k p.2
  massVerdict k (2^p.1.key.free) s.1.1 s.1.2 s.2

theorem test_exact {n k : Nat} {p : Problem} (hp : p.Valid n) :
    test n k p=higherTest n k p := by
  unfold test
  rw [summary_exact hp.2]
  rfl

def count (n k : Nat) (p : Problem) : Option Nat :=
  let s := summary n k p.2
  if s.2 then some (2^p.1.key.free+s.1.2-s.1.1) else none

theorem count_exact {n k : Nat} {p : Problem} (hp : p.Valid n) :
    count n k p=higherCount n k p := by
  unfold count
  rw [summary_exact hp.2]
  rfl

theorem full_count {n : Nat} {p : Problem} (hp : p.Valid n) (hc : Contained n p) :
    count n p.2.length p=some (countForms n p.1.basis (clauses p.2)) := by
  rw [count_exact hp]
  have e := all_levels_exact hp.2
  have h : higherCount n p.2.length p=
      some (2^p.1.key.free+negativeMass n p.2 p.2.length-positiveMass n p.2 p.2.length) := by
    simp [higherCount,e]
  rw [h,higher_count_sound hp hc h]

end PvsNP.CNF.Affine.Union.Weighted
