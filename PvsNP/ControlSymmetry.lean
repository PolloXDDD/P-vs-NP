import PvsNP.PartialRefute

/-! Exact symmetries of the reduced deterministic machine. They rename
states, exchange the two nonblank work symbols, and reflect the work
head. Input bits and the input head are never renamed. -/
set_option autoImplicit false
namespace PvsNP.ControlSymmetry
open TrialNormal (Instruction Program)
open SynthesisTable PartialControl
open RowCNF (symbolIndex symbolOf)

/-- A relabelling of states that leaves the initial state fixed. -/
structure Symmetry (q : Nat) where
  rename : Fin q → Fin q
  unrename : Fin q → Fin q
  leftInv : ∀ s, unrename (rename s)=s
  rightInv : ∀ s, rename (unrename s)=s
  startFixed : ∀ s : Fin q, s.val=0 → rename s=s
  color : Bool
  reflect : Bool

def identity (q : Nat) (color reflect : Bool) : Symmetry q :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,color,reflect⟩

def flipSymbol (f : Bool) (b : Symbol) : Symbol :=
  if f then b.map (! ·) else b

@[simp] theorem flip_none (f : Bool) : flipSymbol f none=none := by cases f <;> rfl
@[simp] theorem flip_twice (f : Bool) (b : Symbol) : flipSymbol f (flipSymbol f b)=b := by
  cases f <;> cases b <;> simp [flipSymbol]

def position (f : Bool) (i : Int) : Int := if f then -i else i

@[simp] theorem position_twice (f : Bool) (i : Int) : position f (position f i)=i := by
  cases f <;> simp [position]

@[simp] theorem position_zero (f : Bool) : position f 0=0 := by cases f <;> decide

theorem position_inj (f : Bool) (i j : Int) : position f i=position f j ↔ i=j := by
  constructor
  · intro h
    simpa using congrArg (position f) h
  · exact congrArg (position f)

def move (f : Bool) (d : Move) : Move :=
  if f then match d with
    | .left => .right
    | .right => .left
    | .stay => .stay
  else d

theorem move_apply (f : Bool) (d : Move) (i : Int) :
    (move f d).apply (position f i)=position f (d.apply i) := by
  cases f <;> cases d <;> simp [move,position,Move.apply] <;> omega

def instruction {q : Nat} (g : Symmetry q) : Instruction q → Instruction q
  | .halt b => .halt b
  | .step s b a d => .step (g.rename s) (flipSymbol g.color b) a (move g.reflect d)

def transform {q : Nat} (g : Symmetry q) (p : Program q) : Program q :=
  fun s a d => instruction g (p (g.unrename s) a (flipSymbol g.color d))

def config {q : Nat} (g : Symmetry q) (c : Config q) : Config q :=
  ⟨g.rename c.state,c.input,c.cert,position g.reflect c.head,
    fun i => flipSymbol g.color (c.work (position g.reflect i))⟩

theorem config_advance {q : Nat} (g : Symmetry q) (c : Config q)
    (s : Fin q) (b : Symbol) (a j d : Move) :
    (config g c).advance (g.rename s) (flipSymbol g.color b) a j (move g.reflect d)
      = config g (c.advance s b a j d) := by
  unfold config Config.advance
  simp only [move_apply]
  congr 1
  funext i
  have eq : i=position g.reflect c.head ↔ position g.reflect i=c.head := by
    rw [← position_inj g.reflect i (position g.reflect c.head),position_twice]
  by_cases e : i=position g.reflect c.head
  · simp [e]
  · have ne : position g.reflect i≠c.head := fun h => e (eq.mpr h)
    simp [e,ne]

theorem run_same {q : Nat} (hq : 0<q) (g : Symmetry q) (p : Program q)
    (x : Bits) (n : Nat) (c : Config q) :
    (TrialNormal.machine hq (transform g p)).run x [] n (config g c)
      = (TrialNormal.machine hq p).run x [] n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Machine.run,Machine.run]
    have tr : (TrialNormal.machine hq (transform g p)).transition (config g c).state
        (load x (config g c).input) (load [] (config g c).cert)
        ((config g c).work (config g c).head)
        = TrialNormal.toAction (instruction g (p c.state (load x c.input) (c.work c.head))) := by
      change TrialNormal.toAction (instruction g (p (g.unrename (g.rename c.state))
        (load x c.input)
        (flipSymbol g.color (flipSymbol g.color (c.work (position g.reflect (position g.reflect c.head))))))) = _
      rw [g.leftInv,position_twice,flip_twice]
    have old : (TrialNormal.machine hq p).transition c.state (load x c.input)
        (load [] c.cert) (c.work c.head)=TrialNormal.toAction (p c.state (load x c.input) (c.work c.head)) := rfl
    rw [tr,old]
    cases e : p c.state (load x c.input) (c.work c.head) with
    | halt b => rfl
    | step s b a d =>
      simp only [instruction,TrialNormal.toAction]
      rw [config_advance,ih]

theorem eval_same {q : Nat} (hq : 0<q) (g : Symmetry q) (p : Program q)
    (x : Bits) (n : Nat) :
    (TrialNormal.machine hq (transform g p)).eval x [] n =
      (TrialNormal.machine hq p).eval x [] n := by
  have init : config g ({state := ⟨0,hq⟩} : Config q) = {state := ⟨0,hq⟩} := by
    simp [config,g.startFixed]
  unfold Machine.eval
  change (TrialNormal.machine hq (transform g p)).run x [] n {state := ⟨0,hq⟩} = _
  rw [← init,run_same]
  rw [init]

/-- Every transformed program can be represented by an original table,
    with the same complete-clock answers on all samples. -/
theorem transformed_table {q : Nat} (hq : 0<q) (g : Symmetry q) (t : Table q) :
    ∃ u : Table q, program u=transform g (program t) ∧
      ∀ x n, (TrialNormal.machine hq (program u)).eval x [] n =
        (TrialNormal.machine hq (program t)).eval x [] n := by
  obtain ⟨u,eq⟩ := program_surjective (transform g (program t))
  exact ⟨u,eq,fun x n => by rw [eq,eval_same]⟩


def atKey {q : Nat} (p : Program q) (k : Key q) : Instruction q :=
  p k.1 (symbolOf k.2.1) (symbolOf k.2.2)

@[simp] theorem atKey_table {q : Nat} (t : Table q) (k : Key q) :
    atKey (program t) k=decode (lookup t k) := by
  simp [atKey,program,lookup]

def preKey {q : Nat} (g : Symmetry q) (k : Key q) : Key q :=
  (g.unrename k.1,k.2.1,symbolIndex (flipSymbol g.color (symbolOf k.2.2)))

theorem transform_at {q : Nat} (g : Symmetry q) (p : Program q) (k : Key q) :
    atKey (transform g p) k=instruction g (atKey p (preKey g k)) := by
  simp [atKey,transform,preKey]

def SemanticExtends {q : Nat} (p : Partial q) (v : Program q) : Prop :=
  ∀ k i, p k=some i → atKey v k=decode i

theorem semantic_of_extends {q : Nat} {p : Partial q} {t : Table q} (h : Extends p t) :
    SemanticExtends p (program t) := by
  intro k i hi
  rw [atKey_table,h k i hi]

/-- Preserve the exact already assigned indices, even without assuming
    injectivity of the instruction encoding. -/
theorem represent_extension {q : Nat} {p : Partial q} {v : Program q}
    (h : SemanticExtends p v) : ∃ u : Table q, Extends p u ∧ program u=v := by
  obtain ⟨t,eq⟩ := program_surjective v
  let u : Table q := fun s a d => (p (s,a,d)).getD (t s a d)
  have ex : Extends p u := by
    intro k i hi
    simp [lookup,u,hi]
  refine ⟨u,ex,?_⟩
  funext s a d
  let k : Key q := (s,symbolIndex a,symbolIndex d)
  have atEq : atKey (program u) k = atKey v k := by
    cases e : p k with
    | none =>
      have same : lookup u k=lookup t k := by simp [lookup,u,e]
      rw [atKey_table,same,←atKey_table,eq]
    | some i => rw [atKey_table,ex k i e,h k i e]
  simpa [atKey,k] using atEq

/-- A symmetry fixes the assigned portion pointwise: it fixes each
    queried address and each already assigned decoded instruction. -/
def Neutral {q : Nat} (g : Symmetry q) (p : Partial q) : Prop :=
  ∀ k i, p k=some i → preKey g k=k ∧ instruction g (decode i)=decode i

theorem transformed_extends {q : Nat} {g : Symmetry q} {p : Partial q} {t : Table q}
    (h : Neutral g p) (he : Extends p t) :
    SemanticExtends p (transform g (program t)) := by
  intro k i hi
  obtain ⟨ka,ac⟩ := h k i hi
  rw [transform_at,ka,atKey_table,he k i hi,ac]

/-- A complete orbit-covering branch rule. The allowed actions need not
    contain every syntactic choice, provided each choice has a symmetry
    representative that preserves the already assigned partial table
    and the queried address. -/
theorem refutes_orbit {q : Nat} (hq : 0<q) {p : Partial q} {ss : List SynthesisSamples.Sample}
    (k : Key q) (allowed : Instruction q → Prop)
    (cover : ∀ i : Index q, ∃ g : Symmetry q, Neutral g p ∧ preKey g k=k ∧
      allowed (instruction g (decode i)))
    (branches : ∀ i, allowed (decode i) → Refutes hq (fill p k i) ss) :
    Refutes hq p ss := by
  intro t he fit
  obtain ⟨g,neu,fixed,ok⟩ := cover (lookup t k)
  obtain ⟨u,eu,eq⟩ := represent_extension (transformed_extends neu he)
  have ki : decode (lookup u k)=instruction g (decode (lookup t k)) := by
    rw [←atKey_table,eq,transform_at,fixed,atKey_table]
  have fu : PartialControl.Fits hq u ss := by
    intro s hs
    rw [eq,eval_same]
    exact fit s hs
  exact branches (lookup u k) (ki.symm ▸ ok) u (fill_extends eu) fu

end PvsNP.ControlSymmetry
