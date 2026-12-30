import PvsNP.CNFTrial

/-!
A reduced, exact finite search space for deterministic SAT trials.
The decider never receives a certificate. The blank tape and its head
can be erased, all controls padded, and the initial state relabelled.
-/
set_option autoImplicit false
namespace PvsNP.TrialNormal

inductive Instruction (q : Nat) where
  | halt (b : Bool)
  | step (state : Fin q) (write : Symbol) (input work : Move)

abbrev Program (q : Nat) := Fin q → Symbol → Symbol → Instruction q

def instructions (q : Nat) : List (Instruction q) :=
  [.halt false,.halt true] ++ (List.finRange q).flatMap fun s =>
    Control.symbols.flatMap fun b => Control.moves.flatMap fun i =>
      Control.moves.map fun k => .step s b i k

theorem mem_instructions {q : Nat} (a : Instruction q) : a ∈ instructions q := by
  cases a with
  | halt b => cases b <;> simp [instructions]
  | step s b i k =>
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨s,List.mem_finRange s,
      List.mem_flatMap.mpr ⟨b,Control.mem_symbols b,
      List.mem_flatMap.mpr ⟨i,Control.mem_moves i,
      List.mem_map.mpr ⟨k,Control.mem_moves k,rfl⟩⟩⟩⟩))

theorem instructions_length (q : Nat) : (instructions q).length = 2+27*q := by
  rw [instructions,List.length_append,Control.length_flat (n:=27) (by intro; rfl),
    List.length_finRange]
  simp
  omega

def programs (q : Nat) : List (Program q) :=
  let w := Control.tables (instructions q) (.halt false) Control.symbols
  let i := Control.tables w (fun _ => .halt false) Control.symbols
  Control.tables i (fun _ _ => .halt false) (List.finRange q)

theorem mem_programs {q : Nat} (p : Program q) : p ∈ programs q :=
  Control.mem_tables _ (Control.mem_tables _ (Control.mem_tables _ mem_instructions
    Control.mem_symbols) Control.mem_symbols) List.mem_finRange p

theorem programs_length (q : Nat) : (programs q).length = (2+27*q)^(9*q) := by
  simp only [programs,Control.tables_length,instructions_length,List.length_finRange,
    show Control.symbols.length=3 from rfl,←Nat.pow_mul]

def toAction {q : Nat} : Instruction q → Action q
  | .halt b => .halt b
  | .step s b i k => .step s b i .stay k

abbrev machine {q : Nat} (h : 0<q) (p : Program q) : Machine :=
  ⟨q,⟨0,h⟩,fun s a _ d => toAction (p s a d)⟩

/-- The swap is its own inverse, including the case that the original
    initial state already has index zero. -/
def swap {q : Nat} (a b s : Fin q) : Fin q :=
  if s=a then b else if s=b then a else s

theorem swap_twice {q : Nat} (a b s : Fin q) :
    swap a b (swap a b s) = s := by
  by_cases eq : a=b
  · subst b
    by_cases hs : s=a <;> simp [swap,hs]
  · by_cases ha : s=a
    · subst s; simp [swap,Ne.symm eq]
    · by_cases hb : s=b
      · subst s; simp [swap,Ne.symm eq]
      · simp [swap,ha,hb]

def zero (m : Machine) : Fin m.q := ⟨0,by have := m.start.isLt; omega⟩

def embed (m : Machine) (r : Nat) (h : m.q≤r) (s : Fin m.q) : Fin r :=
  (swap m.start (zero m) s).castLE h

theorem embed_start (m : Machine) (r : Nat) (h : m.q≤r) :
    (embed m r h m.start).val = 0 := by simp [embed,swap,zero]

def erase {q r : Nat} (f : Fin q → Fin r) : Action q → Instruction r
  | .halt b => .halt b
  | .step s b i _ k => .step (f s) b i k

/-- Normalize the start state, ignore the certificate symbol, erase its
    head movement, and pad unused states with rejecting entries. -/
def normal (m : Machine) (r : Nat) (h : m.q≤r) : Program r :=
  fun s a d =>
    if hs : s.val<m.q then
      erase (embed m r h) (m.transition (swap m.start (zero m) ⟨s.val,hs⟩) a none d)
    else .halt false

theorem normal_entry (m : Machine) (r : Nat) (h : m.q≤r)
    (s : Fin m.q) (a d : Symbol) :
    normal m r h (embed m r h s) a d = erase (embed m r h) (m.transition s a none d) := by
  have lt : (embed m r h s).val<m.q := (swap m.start (zero m) s).isLt
  unfold normal
  rw [dite_eq_left lt]
  have e : (⟨(embed m r h s).val,lt⟩ : Fin m.q) = swap m.start (zero m) s := rfl
  rw [e,swap_twice]

def mapConfig (m : Machine) (r : Nat) (h : m.q≤r) (c : Config m.q) : Config r :=
  ⟨embed m r h c.state,c.input,0,c.head,c.work⟩

theorem normal_run (m : Machine) (r : Nat) (h : m.q≤r) (hr : 0<r)
    (x : Bits) (n : Nat) (c : Config m.q) :
    (machine hr (normal m r h)).run x [] n (mapConfig m r h c) =
      m.run x [] n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have bl : load [] c.cert = none := by simp [load]
    rw [Machine.run.eq_2,Machine.run.eq_2,bl]
    simp only [machine,mapConfig]
    rw [normal_entry]
    cases ht : m.transition c.state (load x c.input) none (c.work c.head) with
    | halt b => rfl
    | step s b i j k =>
      exact ih (c.advance s b i j k)

theorem normal_eval (m : Machine) (r : Nat) (h : m.q≤r) (hr : 0<r)
    (x : Bits) (n : Nat) :
    (machine hr (normal m r h)).eval x [] n = m.eval x [] n := by
  have c : mapConfig m r h {state:=m.start} =
      ({state:=(machine hr (normal m r h)).start} : Config r) := by
    have hs : embed m r h m.start = ⟨0,hr⟩ := Fin.ext (embed_start m r h)
    simp [mapConfig,hs]
  have run := normal_run m r h hr x n {state:=m.start}
  rw [c] at run
  exact run

theorem correctAt_normal (m : Machine) (r : Nat) (h : m.q≤r) (hr : 0<r)
    (p : Bound) (L : Language) (x : Bits) :
    CorrectAt (machine hr (normal m r h)) p L x ↔ CorrectAt m p L x := by
  unfold CorrectAt
  rw [normal_eval]

/-- All machines in this pool have exactly r states, a distinguished
    zero start state, and only 9r relevant table entries. -/
def ReducedTrial (r t : Nat) (hr : 0<r) : Prop :=
  ∀ p ∈ programs r, ∃ x ∈ Prefix.words t, r<x.length ∧
    ¬ CorrectAt (machine hr p) (budget r) CNF.LanguageOfCNF x

theorem trial_iff_reduced (r t : Nat) (hr : 0<r) :
    CNF.CNFTrial r t ↔ ReducedTrial r t hr := by
  rw [CNF.CNFTrial,CNF.project_cnf]
  constructor
  · intro h p _
    exact h (machine hr p) ((Control.mem_pool _ _).mpr (Nat.le_refl _))
  · intro h m hm
    have le := (Control.mem_pool _ _).mp hm
    obtain ⟨x,hx,long,bad⟩ := h (normal m r le) (mem_programs _)
    exact ⟨x,hx,long,fun yes => bad ((correctAt_normal m r le hr _ _ _).mpr yes)⟩

/-- A finite sample refuting all reduced tables suffices for a full trial.
    This is the interface for a future certified symbolic synthesis test. -/
theorem trial_of_sample (r t : Nat) (hr : 0<r) (xs : List Bits)
    (bounds : ∀ x ∈ xs, r<x.length ∧ x.length≤t)
    (bad : ∀ p : Program r, ∃ x ∈ xs,
      ¬ CorrectAt (machine hr p) (budget r) CNF.LanguageOfCNF x) :
    CNF.CNFTrial r t := by
  apply (trial_iff_reduced r t hr).mpr
  intro p _
  obtain ⟨x,hx,b⟩ := bad p
  obtain ⟨lo,hi⟩ := bounds x hx
  exact ⟨x,(Prefix.mem_words _ _).mpr hi,lo,b⟩

end PvsNP.TrialNormal
