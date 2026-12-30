import PvsNP.GridGrowth

/-! Ordered programs with multiple simultaneous branches. The same
transition relation can be read existentially or universally.
Determinization preserves each reachable subset exactly; it is not a
polynomial-time nonemptiness procedure. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram.Branching
open ParityProjection (words words_length word_length)

structure Program (w : Nat) where
  start : List (Fin w)
  next : Nat → Fin w → Bool → List (Fin w)
  accept : Fin w → Bool

def move {w : Nat} (p : Program w) (i : Nat) (ss : List (Fin w))
    (b : Bool) : List (Fin w) :=
  ss.flatMap fun s => p.next i s b

def run {w : Nat} (p : Program w) : Nat → List (Fin w) → Bits → List (Fin w)
  | _,ss,[] => ss
  | i,ss,b::bs => run p (i+1) (move p i ss b) bs

def reachable {w : Nat} (p : Program w) (bs : Bits) : List (Fin w) :=
  run p 0 p.start bs

def universal {w : Nat} (p : Program w) (bs : Bits) : Bool :=
  (reachable p bs).all p.accept

def existential {w : Nat} (p : Program w) (bs : Bits) : Bool :=
  (reachable p bs).any p.accept

def complement {w : Nat} (p : Program w) : Program w :=
  ⟨p.start,p.next,fun s => !(p.accept s)⟩

theorem complement_run {w : Nat} (p : Program w) (i : Nat)
    (ss : List (Fin w)) (bs : Bits) :
    run (complement p) i ss bs=run p i ss bs := by
  induction bs generalizing i ss with
  | nil => rfl
  | cons b bs ih =>
    exact ih (i+1) (move p i ss b)

theorem universal_dual {w : Nat} (p : Program w) (bs : Bits) :
    universal p bs= !(existential (complement p) bs) := by
  unfold universal existential reachable
  rw [complement_run]
  change (run p 0 p.start bs).all p.accept=
    !((run p 0 p.start bs).any fun s => !(p.accept s))
  induction run p 0 p.start bs with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons,List.any_cons,ih]
    cases p.accept s <;> cases ss.any (fun s => !(p.accept s)) <;> rfl

def Same {w : Nat} (a b : List (Fin w)) : Prop :=
  ∀ s, s∈a ↔ s∈b

theorem Same.refl {w : Nat} (ss : List (Fin w)) : Same ss ss := fun _ => Iff.rfl

theorem Same.symm {w : Nat} {a b : List (Fin w)} (h : Same a b) : Same b a :=
  fun s => (h s).symm

theorem Same.trans {w : Nat} {a b c : List (Fin w)} (h : Same a b) (g : Same b c) :
    Same a c := fun s => (h s).trans (g s)

theorem move_congr {w : Nat} (p : Program w) (i : Nat)
    {a b : List (Fin w)} (h : Same a b) (v : Bool) :
    Same (move p i a v) (move p i b v) := by
  intro s
  simp only [move,List.mem_flatMap]
  exact exists_congr (fun t => and_congr (h t) Iff.rfl)

theorem run_congr {w : Nat} (p : Program w) (i : Nat)
    {a b : List (Fin w)} (h : Same a b) (bs : Bits) :
    Same (run p i a bs) (run p i b bs) := by
  induction bs generalizing i a b with
  | nil => exact h
  | cons v vs ih => exact ih (i+1) (move_congr p i h v)

theorem all_congr {w : Nat} {a b : List (Fin w)}
    (h : Same a b) (test : Fin w → Bool) : a.all test=b.all test := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h₀ s hs
  · exact h₀ s ((h s).mpr hs)
  · exact h₀ s ((h s).mp hs)

theorem any_congr {w : Nat} {a b : List (Fin w)}
    (h : Same a b) (test : Fin w → Bool) : a.any test=b.any test := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact exists_congr (fun s => and_congr (h s) Iff.rfl)

def mask {w : Nat} (ss : List (Fin w)) : Bits :=
  List.ofFn (fun i : Fin w => ss.contains i)

theorem mask_length {w : Nat} (ss : List (Fin w)) : (mask ss).length=w := by
  simp [mask]

def unmask (w : Nat) (bs : Bits) : List (Fin w) :=
  (List.finRange w).filter fun i => bs[i.val]?.getD false

theorem unmask_mask {w : Nat} (ss : List (Fin w)) :
    Same (unmask w (mask ss)) ss := by
  intro s
  have lt : s.val<(mask ss).length := by rw [mask_length]; exact s.isLt
  have bit : (mask ss)[s.val]?.getD false=ss.contains s := by
    rw [List.getElem?_eq_getElem lt]
    simp [mask,List.getElem_ofFn]
  simp [unmask,bit]

theorem mask_eq {w : Nat} {ss tt : List (Fin w)} :
    mask ss=mask tt ↔ Same ss tt := by
  constructor
  · intro h
    have eq : Same (unmask w (mask ss)) (unmask w (mask tt)) := by
      rw [h]; exact Same.refl _
    exact (unmask_mask ss).symm.trans (eq.trans (unmask_mask tt))
  · intro h
    unfold mask
    congr 1
    funext i
    exact Bool.eq_iff_iff.mpr ((List.contains_iff_mem).trans
      ((h i).trans List.contains_iff_mem.symm))

def pack {w : Nat} (ss : List (Fin w)) : Fin (2^w) :=
  ⟨(words w).idxOf (mask ss),by
    have h : mask ss∈words w := by
      have m := InterfaceTable.mem_words (mask ss)
      simpa [mask_length] using m
    have lt := List.idxOf_lt_length_iff.mpr h
    simpa [words_length] using lt⟩

def unpack (w : Nat) (s : Fin (2^w)) : List (Fin w) :=
  unmask w ((words w)[s.val]'(by rw [words_length]; exact s.isLt))

theorem unpack_pack {w : Nat} (ss : List (Fin w)) :
    Same (unpack w (pack ss)) ss := by
  unfold unpack pack
  rw [List.getElem_idxOf]
  exact unmask_mask ss

/-- The packed subset is the sole determinized state. Universal and
existential acceptance differ only in the final subset test. -/
def determinize {w : Nat} (p : Program w) (allPaths : Bool) : Diagram (2^w) :=
  ⟨pack p.start,
    fun i s b => pack (move p i (unpack w s) b),
    fun s => if allPaths then (unpack w s).all p.accept else (unpack w s).any p.accept⟩

theorem determinize_run {w : Nat} (p : Program w) (allPaths : Bool)
    (i : Nat) (s : Fin (2^w)) (ss : List (Fin w))
    (h : Same (unpack w s) ss) (bs : Bits) :
    Same (unpack w (DecisionDiagram.run (determinize p allPaths) i s bs))
      (run p i ss bs) := by
  induction bs generalizing i s ss with
  | nil => exact h
  | cons b bs ih =>
    change Same (unpack w (DecisionDiagram.run (determinize p allPaths)
      (i+1) (pack (move p i (unpack w s) b)) bs)) (run p (i+1) (move p i ss b) bs)
    exact ih _ _ _ ((unpack_pack _).trans (move_congr p i h b))

theorem determinize_universal {w : Nat} (p : Program w) (bs : Bits) :
    eval (determinize p true) bs=universal p bs := by
  exact all_congr
    (determinize_run p true 0 (pack p.start) p.start (unpack_pack _) bs)
    p.accept

theorem determinize_existential {w : Nat} (p : Program w) (bs : Bits) :
    eval (determinize p false) bs=existential p bs := by
  exact any_congr
    (determinize_run p false 0 (pack p.start) p.start (unpack_pack _) bs)
    p.accept

theorem run_append {w : Nat} (p : Program w) (i : Nat) (ss : List (Fin w))
    (a b : Bits) :
    run p i ss (a++b)=run p (i+a.length) (run p i ss a) b := by
  induction a generalizing i ss with
  | nil => simp [run]
  | cons v vs ih =>
    simp only [List.cons_append,List.length_cons,run]
    rw [ih]
    congr 1
    omega

theorem same_subset_suffix {w : Nat} (p : Program w) {a b : Bits}
    (len : a.length=b.length) (h : Same (reachable p a) (reachable p b))
    (suffix : Bits) : universal p (a++suffix)=universal p (b++suffix) := by
  unfold universal reachable
  rw [run_append,run_append,len]
  exact all_congr (run_congr p _ h suffix) p.accept

end PvsNP.CNF.DecisionDiagram.Branching
