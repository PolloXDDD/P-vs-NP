import PvsNP.AffineCertificate

/-! Gaussian elimination with an explicit provenance bit mask.
Each current equation is a linear combination of the original rows.
A contradiction therefore returns a selection, not an untrusted
claim about the result of Gaussian elimination. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine.Dual
open ParityProjection (value parity)

structure Tagged where
  eqn : Row
  mask : Bits
  deriving Repr

def column (rs : System) (i : Nat) : Bits := rs.map fun r => value r.1 i
def charges (rs : System) : Bits := rs.map Prod.snd

def Invariant (rs : System) (k : Nat) (t : Tagged) : Prop :=
  t.mask.length=rs.length ∧
  (∀ i, dot t.mask (column rs i)=if i<k then false else value t.eqn.1 (i-k)) ∧
  dot t.mask (charges rs)=t.eqn.2

theorem value_nil (i : Nat) : value [] i=false := by simp [value]
theorem value_cons_zero (b : Bool) (bs : Bits) : value (b::bs) 0=b := by simp [value]
theorem value_cons_succ (b : Bool) (bs : Bits) (i : Nat) :
    value (b::bs) (i+1)=value bs i := by simp [value]

theorem value_head (r : Row) : value r.1 0=head r := by
  cases r with
  | mk a b => cases a <;> rfl

theorem value_tail (r : Row) (i : Nat) : value (tail r).1 i=value r.1 (i+1) := by
  cases r with
  | mk a b => cases a <;> simp [tail,value]

theorem value_add (a b : Bits) (i : Nat) :
    value (addBits a b) i=Bool.xor (value a i) (value b i) := by
  induction a generalizing b i with
  | nil => simp [addBits,value_nil]
  | cons x xs ih =>
    cases b with
    | nil => simp [addBits,value_nil]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => simpa [addBits,value_cons_succ] using ih ys i

theorem dot_zero_left (n : Nat) (w : Bits) : dot (List.replicate n false) w=false := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => cases w <;> simp [List.replicate_succ,dot,ih]

def init : System → List Tagged
  | [] => []
  | r::rs => ⟨r,true::List.replicate rs.length false⟩ ::
      (init rs).map fun t => ⟨t.eqn,false::t.mask⟩

theorem init_projection (rs : System) : (init rs).map Tagged.eqn=rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [init,List.map_map,Function.comp_def,ih]

theorem init_invariant (rs : System) : ∀ t∈init rs, Invariant rs 0 t := by
  induction rs with
  | nil => simp [init]
  | cons r rs ih =>
    intro t ht
    simp only [init,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl|⟨u,hu,rfl⟩
    · refine ⟨by simp,fun i => ?_,?_⟩
      · simp [column,dot,dot_zero_left]
      · simp [charges,dot,dot_zero_left]
    · obtain ⟨len,col,rhs⟩ := ih u hu
      refine ⟨by simp [len],fun i => ?_,?_⟩
      · simpa [column,dot] using col i
      · simpa [charges,dot] using rhs

def plus (p t : Tagged) : Tagged := ⟨addRow p.eqn t.eqn,addBits p.mask t.mask⟩
def shift (t : Tagged) : Tagged := ⟨tail t.eqn,t.mask⟩

theorem plus_invariant {rs : System} {k : Nat} {p t : Tagged}
    (hp : Invariant rs k p) (ht : Invariant rs k t) : Invariant rs k (plus p t) := by
  refine ⟨by simp [plus,add_bits_length,hp.1,ht.1],fun i => ?_,?_⟩
  · simp only [plus,dot_add,hp.2.1 i,ht.2.1 i,addRow]
    split <;> simp [value_add]
  · simp [plus,dot_add,hp.2.2,ht.2.2,addRow]

theorem shift_invariant {rs : System} {k : Nat} {t : Tagged}
    (h : Invariant rs k t) (zero : head t.eqn=false) : Invariant rs (k+1) (shift t) := by
  refine ⟨h.1,fun i => ?_,h.2.2⟩
  change dot t.mask (column rs i)=_
  rw [h.2.1 i]
  by_cases lt : i<k
  · simp [lt,show i<k+1 by omega]
  · by_cases eq : i=k
    · subst i
      simp [value_head,zero]
    · have ge : k+1≤i := by omega
      have sub : i-k=(i-(k+1))+1 := by omega
      simp [lt,show ¬ i<k+1 by omega,shift,value_tail,sub]

def pivot (ts : List Tagged) : Option Tagged := ts.find? fun t => head t.eqn

def reduceTagged (ts : List Tagged) (p : Option Tagged) : List Tagged :=
  match p with
  | none => ts.map shift
  | some t => ts.map fun u => shift (if head u.eqn then plus t u else u)

theorem pivot_projection (ts : List Tagged) :
    (pivot ts).map Tagged.eqn=select (ts.map Tagged.eqn) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : head t.eqn <;> simp [pivot,select,h] at ih ⊢ <;> assumption

theorem reduce_projection (ts : List Tagged) (p : Option Tagged) :
    (reduceTagged ts p).map Tagged.eqn=reduce (ts.map Tagged.eqn) (p.map Tagged.eqn) := by
  cases p with
  | none => simp [reduceTagged,reduce,List.map_map,Function.comp_def,shift]
  | some t =>
    simp only [reduceTagged,Option.map_some,reduce,List.map_map]
    apply List.map_congr_left
    intro u _
    cases h : head u.eqn <;> simp [shift,plus,reduceRow,h]

theorem reduce_invariant {rs : System} {k : Nat} {ts : List Tagged}
    (h : ∀ t∈ts, Invariant rs k t) :
    ∀ t∈reduceTagged ts (pivot ts), Invariant rs (k+1) t := by
  intro t ht
  cases e : pivot ts with
  | none =>
    rw [e,reduceTagged] at ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have h0 := List.find?_eq_none.mp e u hu
    exact shift_invariant (h u hu) (by simpa using h0)
  | some p =>
    rw [e,reduceTagged] at ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    have pm := List.mem_of_find?_eq_some e
    have ph := List.find?_some e
    cases he : head u.eqn
    · simp only [Bool.false_eq_true,ite_false]
      exact shift_invariant (h u hu) he
    · simp only [ite_true]
      apply shift_invariant (plus_invariant (h p pm) (h u hu))
      simp [plus,head_add,ph,he]

/-- Return the provenance of an inconsistent final scalar equation. -/
def descend : Nat → List Tagged → Option Bits
  | 0,ts => (ts.find? fun t => t.eqn.2).map Tagged.mask
  | n+1,ts => descend n (reduceTagged ts (pivot ts))

def generate (n : Nat) (rs : System) : Option Bits := descend n (init rs)

theorem descend_none_iff (n : Nat) (ts : List Tagged) :
    descend n ts=none ↔ (solve n (ts.map Tagged.eqn)).isSome=true := by
  induction n generalizing ts with
  | zero =>
    simp only [descend,solve]
    cases e : ts.find? (fun t => t.eqn.2) with
    | none =>
      have h : (ts.map Tagged.eqn).all (fun r => !r.2)=true := by
        apply List.all_eq_true.mpr
        intro r hr
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
        have z := List.find?_eq_none.mp e t ht
        simpa using z
      simp [h]
    | some t =>
      have h : (ts.map Tagged.eqn).all (fun r => !r.2)=false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have z := List.all_eq_true.mp yes t.eqn (List.mem_map.mpr ⟨t,List.mem_of_find?_eq_some e,rfl⟩)
        have y := List.find?_some e
        simp [y] at z
      simp [h]
  | succ n ih =>
    simp only [descend,solve]
    rw [ih,reduce_projection,pivot_projection]
    cases e : solve n (reduce (ts.map Tagged.eqn) (select (ts.map Tagged.eqn))) <;>
      cases p : select (ts.map Tagged.eqn) <;> simp_all

def Certificate (rs : System) (mask : Bits) : Prop :=
  mask.length=rs.length ∧ (∀ i, dot mask (column rs i)=false) ∧ dot mask (charges rs)=true

theorem descend_certificate {rs : System} {n k : Nat} {ts : List Tagged} {mask : Bits}
    (h : ∀ t∈ts, Invariant rs k t) (bd : Bounded n (ts.map Tagged.eqn))
    (e : descend n ts=some mask) : Certificate rs mask := by
  induction n generalizing k ts with
  | zero =>
    simp only [descend] at e
    cases ef : ts.find? (fun t => t.eqn.2) with
    | none => simp [ef] at e
    | some t =>
      simp [ef] at e
      subst mask
      obtain ⟨len,col,rhs⟩ := h t (List.mem_of_find?_eq_some ef)
      have y := List.find?_some ef
      have empty : t.eqn.1=[] := List.length_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero (bd t.eqn (List.mem_map.mpr ⟨t,List.mem_of_find?_eq_some ef,rfl⟩)))
      refine ⟨len,fun i => ?_,rhs.trans y⟩
      rw [col i,empty]
      split <;> simp [value_nil]
  | succ n ih =>
    apply ih (k:=k+1) (ts:=reduceTagged ts (pivot ts)) (reduce_invariant h) _ e
    rw [reduce_projection,pivot_projection]
    exact reduce_bounded bd (by intro r hr; exact (selected hr).1)

theorem generated_certificate {n : Nat} {rs : System} {mask : Bits}
    (bd : Bounded n rs) (e : generate n rs=some mask) : Certificate rs mask := by
  apply descend_certificate (k:=0) (init_invariant rs) _ e
  simpa [init_projection] using bd

theorem generate_none_iff (n : Nat) (rs : System) :
    generate n rs=none ↔ (solve n rs).isSome=true := by
  rw [generate,descend_none_iff,init_projection]

theorem generate_iff_unsat {n : Nat} {rs : System} (bd : Bounded n rs) :
    (∃ mask,generate n rs=some mask) ↔ ¬ ∃ a : Bits,a.length=n ∧ Model rs a := by
  cases e : generate n rs with
  | none =>
    have y := (generate_none_iff n rs).mp e
    have x := (solve_iff bd).mp y
    simp [x]
  | some mask =>
    constructor
    · intro _
      intro m
      have no := (generate_none_iff n rs).mpr ((solve_iff bd).mpr m)
      rw [e] at no
      contradiction
    · intro _
      exact ⟨mask,rfl⟩

end PvsNP.CNF.Affine.Dual
