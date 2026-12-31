import PvsNP.AffineSystem
import PvsNP.UnaryCompressionElimination

/-! Detect implied parity equations by checking complete bounded-width
clause groups. No guessed XOR constraint is trusted: the finite test
is lifted to every assignment by an explicit locality theorem. -/
set_option autoImplicit false
namespace PvsNP.CNF.Affine
open ParityProjection (words value)
open InterfaceTable (AgreeOn decode_map clauseTest clauseTest_exact clauseTest_congr)
open Residual (satisfies)

def scope (c : Clause) : List Nat := (InterfaceTable.clauseScope c).mergeSort

theorem scope_mem {c : Clause} {x : Nat} :
    x∈scope c ↔ ∃ l∈c,l.index=x := by simp [scope,InterfaceTable.clauseScope]

def group (s : List Nat) (f : Formula) : Formula := f.filter fun c => scope c==s

def test (f : Formula) (a : Nat → Bool) : Bool := f.all fun c => clauseTest c a

theorem test_exact (f : Formula) (a : Nat → Bool) :
    test f a=true ↔ satisfies a f := by
  simp [test,List.all_eq_true,clauseTest_exact,VariableElimination.holds,satisfies]

theorem group_congr (s : List Nat) (f : Formula) {a b : Nat → Bool}
    (h : AgreeOn s a b) : test (group s f) a=test (group s f) b := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,List.all_eq_true]
  have agree : ∀ c∈group s f,clauseTest c a=clauseTest c b := by
    intro c hc
    apply clauseTest_congr
    intro i hi
    have eq : scope c=s := by simpa using (List.mem_filter.mp hc).2
    apply h
    rw [←eq,scope,List.mem_mergeSort]
    exact hi
  constructor <;> intro h' c hc
  · rw [←agree c hc]; exact h' c hc
  · rw [agree c hc]; exact h' c hc

def read (n : Nat) (a : Nat → Bool) : Bits := (List.range n).map a

def row (n : Nat) (s : List Nat) (b : Bool) : Row :=
  ((List.range n).map s.contains,b)

theorem read_length (n : Nat) (a : Nat → Bool) : (read n a).length=n := by simp [read]

theorem read_value (n : Nat) (a : Nat → Bool) {i : Nat} (h : i<n) :
    value (read n a) i=a i := by
  unfold read value
  simp [List.getElem?_eq_getElem (by simpa using h : i<(List.range n).length)]

theorem read_roundtrip (n : Nat) (a : Bits) (h : a.length=n) : read n (value a)=a := by
  apply List.ext_getElem (by simp [read,h])
  intro i hi hi'
  simp [read,value,List.getElem?_eq_getElem hi']

theorem row_length (n : Nat) (s : List Nat) (b : Bool) : (row n s b).1.length=n := by
  simp [row]

theorem dot_mask_congr (is s : List Nat) {a b : Nat → Bool}
    (h : AgreeOn s a b) :
    dot (is.map s.contains) (is.map a)=dot (is.map s.contains) (is.map b) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,dot,ih]
    by_cases e : i∈s
    · rw [h i e]
    · simp [e]

theorem row_congr (n : Nat) (s : List Nat) (b : Bool) {a a' : Nat → Bool}
    (h : AgreeOn s a a') : dot (row n s b).1 (read n a)=dot (row n s b).1 (read n a') :=
  dot_mask_congr (List.range n) s h

/-- Only the variables in s are enumerated, and only when the caller's
width cap permits it. A CNF group can imply a parity equation without
being equivalent to it. -/
def impliesRow (n : Nat) (s : List Nat) (g : Formula) (b : Bool) : Bool :=
  (words s.length).all fun w =>
    let a := InterfaceTable.decode s w
    !test g a || (dot (row n s b).1 (read n a)==b)

def equalsRow (n : Nat) (s : List Nat) (g : Formula) (b : Bool) : Bool :=
  (words s.length).all fun w =>
    let a := InterfaceTable.decode s w
    test g a==(dot (row n s b).1 (read n a)==b)

theorem implies_row_sound {n : Nat} {s : List Nat} {f : Formula} {b : Bool}
    (h : impliesRow n s (group s f) b=true) (a : Nat → Bool)
    (m : satisfies a (group s f)) : Holds (row n s b) (read n a) := by
  have hw : s.map a∈words s.length := by simpa using InterfaceTable.mem_words (s.map a)
  have eq := List.all_eq_true.mp h _ hw
  have ag := decode_map s a
  change (!test (group s f) (InterfaceTable.decode s (s.map a)) ||
    (dot (row n s b).1 (read n (InterfaceTable.decode s (s.map a)))==b))=true at eq
  rw [group_congr s f ag,row_congr n s b ag,(test_exact _ _).mpr m] at eq
  simpa [Holds,row] using eq

theorem equals_row_exact {n : Nat} {s : List Nat} {f : Formula} {b : Bool}
    (h : equalsRow n s (group s f) b=true) (a : Nat → Bool) :
    satisfies a (group s f) ↔ Holds (row n s b) (read n a) := by
  have hw : s.map a∈words s.length := by simpa using InterfaceTable.mem_words (s.map a)
  have eq := List.all_eq_true.mp h _ hw
  have ag := decode_map s a
  change (test (group s f) (InterfaceTable.decode s (s.map a))==
    (dot (row n s b).1 (read n (InterfaceTable.decode s (s.map a)))==b))=true at eq
  rw [group_congr s f ag,row_congr n s b ag] at eq
  have e : test (group s f) a=(dot (row n s b).1 (read n a)==b) := by simpa using eq
  rw [←test_exact,e]
  simp [Holds,row]

theorem equals_implies (n : Nat) (s : List Nat) (g : Formula) (b : Bool)
    (h : equalsRow n s g b=true) : impliesRow n s g b=true := by
  apply List.all_eq_true.mpr
  intro w hw
  have eq := List.all_eq_true.mp h w hw
  change (test g (InterfaceTable.decode s w)==(dot (row n s b).1 (read n (InterfaceTable.decode s w))==b))=true at eq
  have e : test g (InterfaceTable.decode s w)=(dot (row n s b).1 (read n (InterfaceTable.decode s w))==b) := by simpa using eq
  change (!test g (InterfaceTable.decode s w) || (dot (row n s b).1 (read n (InterfaceTable.decode s w))==b))=true
  rw [e]
  cases dot (row n s b).1 (read n (InterfaceTable.decode s w)) <;> cases b <;> decide

def scopes (f : Formula) : List (List Nat) := (f.map scope).eraseDups

def extractGroup (cap n : Nat) (s : List Nat) (f : Formula) : System :=
  if s.length≤cap then
    ([false,true].filter fun b => impliesRow n s (group s f) b).map (row n s)
  else []

def extract (cap n : Nat) (f : Formula) : System :=
  (scopes f).flatMap fun s => extractGroup cap n s f

theorem extract_group_sound {cap n : Nat} {s : List Nat} {f : Formula} {a : Nat → Bool}
    (m : satisfies a f) : Model (extractGroup cap n s f) (read n a) := by
  intro r hr
  unfold extractGroup at hr
  split at hr
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact implies_row_sound (List.mem_filter.mp hb).2 a (fun c hc => m c (List.mem_filter.mp hc).1)
  · contradiction

theorem extract_sound {cap n : Nat} {f : Formula} {a : Nat → Bool}
    (m : satisfies a f) : Model (extract cap n f) (read n a) := by
  intro r hr
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hr
  exact extract_group_sound m r hm

theorem extract_group_bounded (cap n : Nat) (s : List Nat) (f : Formula) :
    Bounded n (extractGroup cap n s f) := by
  intro r hr
  unfold extractGroup at hr
  split at hr
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    simp [row]
  · contradiction

theorem extract_bounded (cap n : Nat) (f : Formula) : Bounded n (extract cap n f) := by
  intro r hr
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hr
  exact extract_group_bounded cap n s f r hm

theorem extract_inconsistent {cap n : Nat} {f : Formula}
    (h : solve n (extract cap n f)=none) : ¬ Satisfiable f := by
  rintro ⟨a,m⟩
  obtain ⟨w,hw⟩ := solve_complete (extract_bounded cap n f) (read_length n a) (extract_sound m)
  rw [h] at hw
  contradiction

/-- Exact coverage is a certificate that no nonlinear constraint is
left: every original scope group equals one extracted equation. -/
def fullyAffine (cap n : Nat) (f : Formula) : Bool :=
  (scopes f).all fun s => s.length≤cap &&
    [false,true].any fun b => equalsRow n s (group s f) b

theorem full_affine_model {cap n : Nat} {f : Formula} {a : Nat → Bool}
    (h : fullyAffine cap n f=true) (m : Model (extract cap n f) (read n a)) :
    satisfies a f := by
  intro c hc
  have hs : scope c∈scopes f := by simp [scopes]; exact ⟨c,hc,rfl⟩
  have ev := List.all_eq_true.mp h _ hs
  obtain ⟨w,ex⟩ := Bool.and_eq_true_iff.mp ev
  have width : (scope c).length≤cap := of_decide_eq_true w
  obtain ⟨b,hb,he⟩ := List.any_eq_true.mp ex
  have hr : row n (scope c) b∈extract cap n f := by
    apply List.mem_flatMap.mpr
    refine ⟨scope c,hs,?_⟩
    simp only [extractGroup,width,ite_true,List.mem_map]
    exact ⟨b,List.mem_filter.mpr ⟨hb,equals_implies n _ _ _ he⟩,rfl⟩
  exact (equals_row_exact he a).mpr (m _ hr) c (List.mem_filter.mpr ⟨hc,by simp⟩)

/-- A verified decision controller: reject inconsistent affine
constraints, accept only a checked original witness, otherwise use
the exact modular SAT evaluator. -/
def fastSAT (cap n : Nat) (f : Formula) : Bool :=
  match solve n (extract cap n f) with
  | none => false
  | some a =>
    if test f (value a) then true
    else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f

theorem fast_sat_correct {cap n : Nat} {f : Formula} (h : BooleanPolynomial.Bounded n f) :
    fastSAT cap n f=true ↔ Satisfiable f := by
  unfold fastSAT
  cases e : solve n (extract cap n f)
  · simp only [Bool.false_eq_true,false_iff]
    exact extract_inconsistent e
  · next a =>
    change (if test f (value a) then true else UnaryWeight.Compression.sat UnaryWeight.Compression.projective n f)=true ↔ Satisfiable f
    split
    next yes => exact ⟨fun _ => ⟨value a,(test_exact f _).mp yes⟩,fun _ => rfl⟩
    next no => exact UnaryWeight.Compression.sat_correct _ h

theorem affine_witness {cap n : Nat} {f : Formula} {a : Bits}
    (h : fullyAffine cap n f=true) (e : solve n (extract cap n f)=some a) :
    satisfies (value a) f := by
  obtain ⟨len,m⟩ := solve_sound (extract_bounded cap n f) e
  apply full_affine_model h
  rw [read_roundtrip n a len]
  exact m

theorem fully_affine_decision {cap n : Nat} {f : Formula}
    (h : fullyAffine cap n f=true) :
    fastSAT cap n f=(solve n (extract cap n f)).isSome := by
  unfold fastSAT
  cases e : solve n (extract cap n f) with
  | none => rfl
  | some a => simp [(test_exact f _).mpr (affine_witness h e)]

end PvsNP.CNF.Affine
