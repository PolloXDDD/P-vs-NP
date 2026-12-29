import PvsNP.Machine

/-!
Finite tape windows for bounded executions of the original three-tape
machine. A radius B gives 2B+1 cells, with the initial heads at the center.
We prove that no truncation changes a computation within its step budget.
-/
set_option autoImplicit false
namespace PvsNP.Window

abbrev Coord (B : Nat) := Fin (2*B+1)
abbrev Row (B : Nat) := Coord B → Symbol

def pos {B : Nat} (i : Coord B) : Int := (i.val : Int) - B

def Inside (B : Nat) (z : Int) : Prop := -(B : Int) ≤ z ∧ z ≤ B

instance (B : Nat) (z : Int) : Decidable (Inside B z) := by unfold Inside; infer_instance

theorem pos_inside {B : Nat} (i : Coord B) : Inside B (pos i) := by
  have h := i.isLt
  unfold Inside pos
  omega

def coord (B : Nat) (z : Int) (h : Inside B z) : Coord B :=
  ⟨(z+B).toNat, by unfold Inside at h; omega⟩

@[simp] theorem pos_coord (B : Nat) (z : Int) (h : Inside B z) :
    pos (coord B z h) = z := by
  unfold pos coord Inside at *
  simp only
  omega

theorem pos_inj {B : Nat} {i j : Coord B} (h : pos i = pos j) : i = j := by
  apply Fin.ext
  unfold pos at h
  omega

@[simp] theorem coord_pos {B : Nat} (i : Coord B) :
    coord B (pos i) (pos_inside i) = i := pos_inj (pos_coord _ _ _)

theorem inside_grow {r B : Nat} {z : Int} (hr : Inside r z) (le : r ≤ B) :
    Inside B z := by unfold Inside at *; omega

theorem move_inside {r : Nat} {z : Int} (h : Inside r z) (d : Move) :
    Inside (r+1) (d.apply z) := by
  cases d <;> simp [Inside,Move.apply] at * <;> omega

/-- Boundary violations are explicit, not silently clamped or wrapped. -/
def shift {B : Nat} (d : Move) (i : Coord B) : Option (Coord B) :=
  if h : Inside B (d.apply (pos i)) then some (coord B _ h) else none

theorem shift_coord (B : Nat) (z : Int) (d : Move) (h : Inside B z)
    (ht : Inside B (d.apply z)) :
    shift d (coord B z h) = some (coord B (d.apply z) ht) := by
  simp [shift,ht]

structure Frame (q B : Nat) where
  state : Fin q
  input : Coord B
  cert : Coord B
  head : Coord B
  work : Row B

def Fits {q : Nat} (B : Nat) (c : Config q) : Prop :=
  Inside B c.input ∧ Inside B c.cert ∧ Inside B c.head

theorem fits_grow {q r B : Nat} {c : Config q} (h : Fits r c) (le : r ≤ B) :
    Fits B c := ⟨inside_grow h.1 le,inside_grow h.2.1 le,inside_grow h.2.2 le⟩

theorem fits_advance {q r : Nat} (c : Config q) (s : Fin q) (b : Symbol)
    (i j k : Move) (h : Fits r c) :
    Fits (r+1) (c.advance s b i j k) :=
  ⟨move_inside h.1 i,move_inside h.2.1 j,move_inside h.2.2 k⟩

def restrict {q : Nat} (B : Nat) (c : Config q) (h : Fits B c) : Frame q B :=
  { state := c.state, input := coord B c.input h.1, cert := coord B c.cert h.2.1,
    head := coord B c.head h.2.2, work := fun i => c.work (pos i) }

def cut {B : Nat} (t : Tape) : Row B := fun i => t (pos i)

/-- Write only the current work cell, then move all three heads. -/
def Frame.advance {q B : Nat} (c : Frame q B) (s : Fin q) (b : Symbol)
    (i j k : Move) : Option (Frame q B) := do
  let u ← shift i c.input
  let v ← shift j c.cert
  let w ← shift k c.head
  pure ⟨s,u,v,w,fun z => if z = c.head then b else c.work z⟩

theorem restrict_advance {q : Nat} (B : Nat) (c : Config q) (s : Fin q) (b : Symbol)
    (i j k : Move) (h : Fits B c) (ha : Fits B (c.advance s b i j k)) :
    (restrict B c h).advance s b i j k = some (restrict B (c.advance s b i j k) ha) := by
  have hi : Inside B (i.apply c.input) := ha.1
  have hj : Inside B (j.apply c.cert) := ha.2.1
  have hk : Inside B (k.apply c.head) := ha.2.2
  simp only [Frame.advance,restrict,shift_coord B c.input i h.1 hi,
    shift_coord B c.cert j h.2.1 hj,shift_coord B c.head k h.2.2 hk,
    Option.pure_def]
  change some (⟨s, coord B (i.apply c.input) hi, coord B (j.apply c.cert) hj,
    coord B (k.apply c.head) hk, fun z => if z = coord B c.head h.2.2 then b else c.work (pos z)⟩ : Frame q B) = _
  rw [Option.some.injEq]
  congr 1
  funext z
  change (if z = coord B c.head h.2.2 then b else c.work (pos z)) =
    if pos z = c.head then b else c.work (pos z)
  have eq : z = coord B c.head h.2.2 ↔ pos z = c.head := by
    constructor
    · intro hz; rw [hz,pos_coord]
    · intro hz; apply pos_inj; rwa [pos_coord]
  by_cases he : z = coord B c.head h.2.2
  · rw [ite_eq_left he,ite_eq_left (eq.mp he)]
  · rw [ite_eq_right he,ite_eq_right (fun hz => he (eq.mpr hz))]

/-- A finite execution uses only the cut input and certificate rows. A
    boundary error returns none; otherwise the original stopping semantics
    are identical. -/
def run (m : Machine) {B : Nat} (x w : Row B) : Nat → Frame m.q B → Option Bool
  | 0, _ => none
  | n+1, c =>
    match m.transition c.state (x c.input) (w c.cert) (c.work c.head) with
    | .halt b => some b
    | .step s b i j k =>
      match c.advance s b i j k with
      | none => none
      | some next => run m x w n next

/-- The remaining budget plus the current maximum head radius fits inside
    the window. This is a sufficient invariant even for nonhalting sources. -/
theorem run_restrict (m : Machine) (x w : Bits) (B n r : Nat) (c : Config m.q)
    (h : Fits r c) (le : r+n ≤ B) :
    run m (cut (load x)) (cut (load w)) n (restrict B c (fits_grow h (by omega))) =
      m.run x w n c := by
  induction n generalizing c r with
  | zero => rfl
  | succ n ih =>
    rw [run,Machine.run.eq_2]
    simp only [cut,restrict,pos_coord]
    cases ht : m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | halt b => rfl
    | step s b i j k =>
      have ha := fits_advance c s b i j k h
      have fit : Fits B (c.advance s b i j k) := fits_grow ha (by omega)
      have hc : Fits B c := fits_grow h (by omega)
      change (match (restrict B c hc).advance s b i j k with
        | none => none
        | some next => run m (cut (load x)) (cut (load w)) n next) = _
      rw [restrict_advance B c s b i j k hc fit]
      exact ih (r+1) _ ha (by omega)

/-- The initial configuration fits in the zero-radius window. -/
theorem initial_fits (m : Machine) : Fits 0 ({state:=m.start} : Config m.q) := by
  simp [Fits,Inside]

def initial (m : Machine) (B : Nat) : Frame m.q B :=
  restrict B {state:=m.start} (fits_grow (initial_fits m) (Nat.zero_le B))

theorem eval_exact (m : Machine) (x w : Bits) (B n : Nat) (h : n ≤ B) :
    run m (cut (load x)) (cut (load w)) n (initial m B) = m.eval x w n :=
  run_restrict m x w B n 0 {state:=m.start} (initial_fits m) (by omega)

/-- For n steps, no cell outside [-n,n] can matter even if the input or
    certificate is very long. The statement includes rejection and timeout. -/
theorem radius_exact (m : Machine) (x w : Bits) (n : Nat) :
    run m (cut (load x)) (cut (load w)) n (initial m n) = m.eval x w n :=
  eval_exact m x w n n (Nat.le_refl _)

/-- Status is separate from the machine's finite state. The tableau can
    therefore use a fixed number of time rows, padding after an actual halt. -/
structure Snapshot (q B : Nat) where
  frame : Frame q B
  result : Option Bool := none

def tick (m : Machine) {B : Nat} (x w : Row B)
    (s : Snapshot m.q B) : Option (Snapshot m.q B) :=
  match s.result with
  | some _ => some s
  | none =>
    let c := s.frame
    match m.transition c.state (x c.input) (w c.cert) (c.work c.head) with
    | .halt b => some ⟨c,some b⟩
    | .step u b i j k => (c.advance u b i j k).map (fun f => ⟨f,none⟩)

def iterate (m : Machine) {B : Nat} (x w : Row B) :
    Nat → Snapshot m.q B → Option (Snapshot m.q B)
  | 0,s => some s
  | n+1,s => (tick m x w s).bind (iterate m x w n)

theorem tick_halted (m : Machine) {B : Nat} (x w : Row B)
    (f : Frame m.q B) (b : Bool) :
    tick m x w ⟨f,some b⟩ = some ⟨f,some b⟩ := rfl

theorem iterate_halted (m : Machine) {B : Nat} (x w : Row B)
    (f : Frame m.q B) (b : Bool) (n : Nat) :
    iterate m x w n ⟨f,some b⟩ = some ⟨f,some b⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- The padded execution always exists for a sufficiently large window,
    including if the original computation times out. The result field
    agrees with the original run, while boundary failure stays distinct. -/
theorem iterate_restrict (m : Machine) (x w : Bits) (B n r : Nat) (c : Config m.q)
    (h : Fits r c) (le : r+n ≤ B) :
    ∃ s : Snapshot m.q B,
      iterate m (cut (load x)) (cut (load w)) n
        ⟨restrict B c (fits_grow h (by omega)),none⟩ = some s ∧
      s.result = m.run x w n c := by
  induction n generalizing c r with
  | zero => exact ⟨_,rfl,rfl⟩
  | succ n ih =>
    rw [iterate,Machine.run.eq_2]
    simp only [tick,cut,restrict,pos_coord]
    cases ht : m.transition c.state (load x c.input) (load w c.cert) (c.work c.head) with
    | halt b =>
      refine ⟨⟨restrict B c (fits_grow h (by omega)),some b⟩,?_,rfl⟩
      exact iterate_halted m _ _ _ _ _
    | step u b i j k =>
      have ha := fits_advance c u b i j k h
      have fit : Fits B (c.advance u b i j k) := fits_grow ha (by omega)
      have hc : Fits B c := fits_grow h (by omega)
      change ∃ s, (((restrict B c hc).advance u b i j k).map (fun f => ⟨f,none⟩)).bind
        (iterate m (cut (load x)) (cut (load w)) n) = some s ∧
          s.result = m.run x w n (c.advance u b i j k)
      rw [restrict_advance B c u b i j k hc fit]
      exact ih (r+1) _ ha (by omega)

theorem iterate_exact (m : Machine) (x w : Bits) (B n : Nat) (h : n ≤ B) :
    ∃ s : Snapshot m.q B,
      iterate m (cut (load x)) (cut (load w)) n ⟨initial m B,none⟩ = some s ∧
        s.result = m.eval x w n :=
  iterate_restrict m x w B n 0 {state:=m.start} (initial_fits m) (by omega)

/-- The finite trace includes the initial row and one row per transition,
    padded by copying the halting row. -/
def trace (m : Machine) {B : Nat} (x w : Row B) :
    Nat → Snapshot m.q B → Option (List (Snapshot m.q B))
  | 0,s => some [s]
  | n+1,s => (tick m x w s).bind fun next => (trace m x w n next).map (s :: ·)

theorem trace_head (m : Machine) {B n : Nat} {x w : Row B} {s : Snapshot m.q B}
    {tr : List (Snapshot m.q B)} (h : trace m x w n s = some tr) :
    tr.head? = some s := by
  cases n with
  | zero => cases h; rfl
  | succ n =>
    simp only [trace] at h
    cases ht : tick m x w s with
    | none => simp [ht] at h
    | some next =>
      simp only [ht] at h
      cases htr : trace m x w n next with
      | none => simp [htr] at h
      | some rest =>
        change (trace m x w n next).map (s :: ·) = some tr at h
        rw [htr] at h
        change some (s::rest) = some tr at h
        cases h
        rfl

/-- Existence, length, and last-row correspondence, proved from the
    actual deterministic tick function. -/
theorem trace_of_iterate (m : Machine) {B n : Nat} (x w : Row B)
    (s last : Snapshot m.q B) (h : iterate m x w n s = some last) :
    ∃ tr : List (Snapshot m.q B), trace m x w n s = some tr ∧
      tr.length = n+1 ∧ tr.getLast? = some last := by
  induction n generalizing s with
  | zero =>
    cases h
    exact ⟨[last],rfl,rfl,rfl⟩
  | succ n ih =>
    rw [iterate] at h
    cases ht : tick m x w s with
    | none => simp [ht] at h
    | some next =>
      have hn : iterate m x w n next = some last := by simpa [ht] using h
      obtain ⟨tr,heq,hlen,hlast⟩ := ih next hn
      refine ⟨s::tr,?_,by simp [hlen],?_⟩
      · simp [trace,ht,heq]
      · cases tr with
        | nil => simp at hlen
        | cons a tr => exact hlast

theorem trace_exact (m : Machine) (x w : Bits) (B n : Nat) (h : n ≤ B) :
    ∃ tr : List (Snapshot m.q B), ∃ last : Snapshot m.q B,
      trace m (cut (load x)) (cut (load w)) n ⟨initial m B,none⟩ = some tr ∧
      tr.length = n+1 ∧ tr.getLast? = some last ∧
      last.result = m.eval x w n := by
  obtain ⟨last,run,result⟩ := iterate_exact m x w B n h
  obtain ⟨tr,ht,hlen,hlast⟩ := trace_of_iterate m _ _ _ _ run
  exact ⟨tr,last,ht,hlen,hlast,result⟩

/-- Local adjacency conditions suffice to determine the entire trace. -/
def Path (m : Machine) {B : Nat} (x w : Row B) :
    List (Snapshot m.q B) → Prop
  | [] => True
  | [_] => True
  | s::t::rest => tick m x w s = some t ∧ Path m x w (t::rest)

theorem trace_path (m : Machine) {B n : Nat} (x w : Row B)
    (s : Snapshot m.q B) (tr : List (Snapshot m.q B))
    (h : trace m x w n s = some tr) :
    Path m x w tr ∧ tr.length = n+1 := by
  induction n generalizing s tr with
  | zero =>
    cases h
    exact ⟨True.intro,rfl⟩
  | succ n ih =>
    rw [trace] at h
    cases ht : tick m x w s with
    | none => simp [ht] at h
    | some t =>
      rw [ht] at h
      change (trace m x w n t).map (s :: ·) = some tr at h
      cases hr : trace m x w n t with
      | none => simp [hr] at h
      | some rest =>
        rw [hr] at h
        change some (s::rest) = some tr at h
        cases h
        obtain ⟨path,len⟩ := ih t rest hr
        have head := trace_head m hr
        cases rest with
        | nil => simp at head
        | cons u rest =>
          have eq : u = t := Option.some.inj head
          subst u
          exact ⟨⟨ht,path⟩,by simp [List.length_cons] at len ⊢; omega⟩

theorem path_trace (m : Machine) {B : Nat} (x w : Row B)
    (s : Snapshot m.q B) (rest : List (Snapshot m.q B))
    (h : Path m x w (s::rest)) :
    trace m x w rest.length s = some (s::rest) := by
  induction rest generalizing s with
  | nil => rfl
  | cons t rest ih =>
    have step : tick m x w s = some t := h.1
    have tail : Path m x w (t::rest) := h.2
    simp [trace,step,ih t tail]

theorem trace_iff_path (m : Machine) {B : Nat} (x w : Row B)
    (s : Snapshot m.q B) (n : Nat) (tr : List (Snapshot m.q B)) :
    trace m x w n s = some tr ↔
      tr.head? = some s ∧ tr.length = n+1 ∧ Path m x w tr := by
  constructor
  · intro h
    obtain ⟨path,len⟩ := trace_path m _ _ _ _ h
    exact ⟨trace_head m h,len,path⟩
  · rintro ⟨head,len,path⟩
    cases tr with
    | nil => simp at head
    | cons t rest =>
      have eq : t = s := Option.some.inj head
      subst t
      have eqn : n = rest.length := by simp at len; omega
      subst n
      exact path_trace m x w s rest path

/-- The acceptance predicate is now a finite sequence of local transition
    constraints with an initial and final condition. No CNF encoding has
    been assumed yet. -/
theorem accepts_iff_path (m : Machine) (x w : Bits) (n : Nat) :
    m.eval x w n = some true ↔
      ∃ (tr : List (Snapshot m.q n)) (last : Snapshot m.q n),
        tr.head? = some ⟨initial m n,none⟩ ∧ tr.length = n+1 ∧
        Path m (cut (load x)) (cut (load w)) tr ∧
        tr.getLast? = some last ∧ last.result = some true := by
  obtain ⟨tr,last,htr,hlen,hlast,hr⟩ := trace_exact m x w n n (Nat.le_refl _)
  constructor
  · intro yes
    have path := (trace_iff_path m _ _ _ _ _).mp htr
    exact ⟨tr,last,path.1,hlen,path.2.2,hlast,hr.trans yes⟩
  · rintro ⟨tr',last',head,len,path,hlast',yes⟩
    have hx := (trace_iff_path m _ _ _ _ _).mpr ⟨head,len,path⟩
    have eq : tr = tr' := Option.some.inj (htr.symm.trans hx)
    have eql : last = last' := Option.some.inj (hlast.symm.trans (eq ▸ hlast'))
    exact hr.symm.trans (eql ▸ yes)

/-- Read-only tape contents beyond the window are irrelevant. In particular
    an unknown certificate can be truncated before tableau construction. -/
theorem cut_take (B : Nat) (w : Bits) :
    (cut (B:=B) (load (w.take (B+1)))) = cut (load w) := by
  funext i
  unfold cut load
  by_cases h : pos i < 0
  · simp [h]
  · have hp := (pos_inside i).2
    have hi : (pos i).toNat < B+1 := by omega
    simp [h,List.getElem?_take_of_lt hi]

theorem eval_prefix (m : Machine) (x w : Bits) (n : Nat) :
    m.eval (x.take (n+1)) (w.take (n+1)) n = m.eval x w n := by
  rw [← radius_exact m (x.take (n+1)) (w.take (n+1)) n,
    ← radius_exact m x w n,cut_take,cut_take]

theorem cert_prefix (m : Machine) (x w : Bits) (n : Nat) :
    m.eval x (w.take (n+1)) n = m.eval x w n := by
  rw [← radius_exact m x (w.take (n+1)) n,← radius_exact m x w n,cut_take]

/-- A certificate bound b and a step horizon n can be enforced
    simultaneously with at most min(b,n+1) unknown certificate bits. -/
theorem bounded_cert_iff (m : Machine) (x : Bits) (b n : Nat) :
    (∃ w : Bits, w.length ≤ b ∧ m.eval x w n = some true) ↔
      ∃ w : Bits, w.length ≤ min b (n+1) ∧ m.eval x w n = some true := by
  constructor
  · rintro ⟨w,len,yes⟩
    refine ⟨w.take (n+1),?_,?_⟩
    · rw [List.length_take]
      omega
    · rwa [cert_prefix]
  · rintro ⟨w,len,yes⟩
    exact ⟨w,Nat.le_trans len (Nat.min_le_left _ _),yes⟩

private def walkLeft : Machine where
  q := 1
  start := 0
  transition := fun s a _ _ =>
    if a.isNone then .halt true else .step s none .left .stay .stay

#guard run walkLeft (cut (load [true])) (cut (load [])) 2 (initial walkLeft 2) == some true
#guard run walkLeft (cut (load [true])) (cut (load [])) 2 (initial walkLeft 0) == none
#guard (trace walkLeft (cut (load [true])) (cut (load [])) 5 ⟨initial walkLeft 5,none⟩).map List.length == some 6
#guard (iterate walkLeft (cut (load [true])) (cut (load [])) 5 ⟨initial walkLeft 5,none⟩).map (·.result) == some (some true)
#guard (iterate walkLeft (cut (load [true])) (cut (load [])) 1 ⟨initial walkLeft 1,none⟩).map (·.result) == some none

end PvsNP.Window
