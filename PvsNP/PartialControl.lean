import PvsNP.FastLabels
import PvsNP.SynthesisTable

/-! Demand-driven execution of partially specified controls. A missing
transition is not a rejection: it is a branch point. A finished trace,
including an exhausted trace, is invariant under every completion. -/
set_option autoImplicit false
namespace PvsNP.PartialControl
open SynthesisTable
open SynthesisSamples
open RowCNF (symbolIndex)

abbrev Key (q : Nat) := Fin q × Fin 3 × Fin 3
abbrev Partial (q : Nat) := Key q → Option (Index q)

def lookup {q : Nat} (t : Table q) (k : Key q) : Index q :=
  t k.1 k.2.1 k.2.2

def Extends {q : Nat} (p : Partial q) (t : Table q) : Prop :=
  ∀ k i, p k=some i → lookup t k=i

def empty (q : Nat) : Partial q := fun _ => none
def fill {q : Nat} (p : Partial q) (k : Key q) (i : Index q) : Partial q :=
  fun j => if j=k then some i else p j

def complete {q : Nat} (p : Partial q) : Table q :=
  fun s a d => (p (s,a,d)).getD ⟨0,by unfold actionCount; omega⟩

theorem complete_extends {q : Nat} (p : Partial q) : Extends p (complete p) := by
  intro k i h
  simp [lookup,complete,h]

theorem fill_extends {q : Nat} {p : Partial q} {t : Table q} {k : Key q}
    (h : Extends p t) : Extends (fill p k (lookup t k)) t := by
  intro j i hi
  unfold fill at hi
  split at hi
  · rename_i he
    subst j
    exact Option.some.inj hi
  · exact h _ _ hi

theorem extends_before_fill {q : Nat} {p : Partial q} {t : Table q}
    {k : Key q} {i : Index q} (none : p k=none) (h : Extends (fill p k i) t) :
    Extends p t := by
  intro j a hj
  apply h
  by_cases e : j=k
  · subst j; rw [none] at hj; contradiction
  · simp [fill,e,hj]

inductive Outcome (q : Nat) where
  | done (result : Option Bool)
  | query (key : Key q)

def key {q : Nat} (x : Bits) (c : Config q) : Key q :=
  (c.state,symbolIndex (load x c.input),symbolIndex (c.work c.head))

def run {q : Nat} (p : Partial q) (x : Bits) : Nat → Config q → Outcome q
  | 0, _ => .done none
  | n+1, c =>
    match p (key x c) with
    | none => .query (key x c)
    | some i =>
      match decode i with
      | .halt b => .done (some b)
      | .step s b a d => run p x n (c.advance s b a .stay d)

theorem done_sound {q : Nat} (hq : 0<q) {p : Partial q} {t : Table q}
    (h : Extends p t) (x : Bits) (n : Nat) (c : Config q) (b : Option Bool)
    (done : run p x n c=.done b) :
    (TrialNormal.machine hq (program t)).run x [] n c=b := by
  induction n generalizing c with
  | zero => simpa [run,Machine.run] using (Outcome.done.inj done)
  | succ n ih =>
    simp only [run] at done
    cases eq : p (key x c) with
    | none => simp [eq] at done
    | some i =>
      rw [eq] at done
      have a := h _ i eq
      have tr : program t c.state (load x c.input) (c.work c.head)=decode i := by
        simp [program,lookup,key] at a ⊢
        rw [a]
      rw [Machine.run]
      have eqtr : (TrialNormal.machine hq (program t)).transition c.state (load x c.input)
          (load [] c.cert) (c.work c.head) = TrialNormal.toAction (decode i) := by
        change TrialNormal.toAction (program t c.state (load x c.input) (c.work c.head)) = _
        rw [tr]
      rw [eqtr]
      cases di : decode i with
      | halt v =>
        simp [di] at done
        simpa [di,TrialNormal.toAction] using done
      | step s v a d => simpa [di,TrialNormal.toAction] using ih (c.advance s v a .stay d) (by simpa [di] using done)

theorem query_unknown {q : Nat} {p : Partial q} (x : Bits) (n : Nat) (c : Config q)
    (k : Key q) (h : run p x n c=.query k) : p k=none := by
  induction n generalizing c with
  | zero => simp [run] at h
  | succ n ih =>
    simp only [run] at h
    cases eq : p (key x c) with
    | none =>
      rw [eq] at h
      cases h
      exact eq
    | some i =>
      rw [eq] at h
      cases di : decode i with
      | halt b => simp [di] at h
      | step s b a d => exact ih (c.advance s b a .stay d) (by simpa [di] using h)

def evaluate {q : Nat} (hq : 0<q) (p : Partial q) (s : Sample) : Outcome q :=
  run p s.word s.time { state := ⟨0,hq⟩ }

inductive Inspection (q : Nat) where
  | pass
  | fail
  | query (key : Key q)

def inspect {q : Nat} (hq : 0<q) (p : Partial q) : List Sample → Inspection q
  | [] => .pass
  | s::ss =>
    match evaluate hq p s with
    | .query k =>
      match inspect hq p ss with
      | .fail => .fail
      | _ => .query k
    | .done b => if b=some s.label then inspect hq p ss else .fail

def Fits {q : Nat} (hq : 0<q) (t : Table q) (ss : List Sample) : Prop :=
  ∀ s ∈ ss, (TrialNormal.machine hq (program t)).eval s.word [] s.time=some s.label

theorem pass_sound {q : Nat} (hq : 0<q) {p : Partial q} {t : Table q}
    (he : Extends p t) (ss : List Sample) (h : inspect hq p ss=.pass) : Fits hq t ss := by
  induction ss with
  | nil => simp [Fits]
  | cons s ss ih =>
    simp only [inspect] at h
    cases e : evaluate hq p s with
    | query k =>
      simp only [e] at h
      cases ihs : inspect hq p ss <;> simp [ihs] at h
    | done b =>
      simp only [e] at h
      split at h
      · rename_i eq
        have r := done_sound hq he s.word s.time { state := ⟨0,hq⟩ } b e
        rw [eq] at r
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact r
        · exact ih h u hu
      · contradiction

theorem fail_sound {q : Nat} (hq : 0<q) {p : Partial q} {t : Table q}
    (he : Extends p t) (ss : List Sample) (h : inspect hq p ss=.fail) : ¬ Fits hq t ss := by
  intro fit
  induction ss with
  | nil => simp [inspect] at h
  | cons s ss ih =>
    simp only [inspect] at h
    cases e : evaluate hq p s with
    | query k =>
      simp only [e] at h
      cases ihs : inspect hq p ss with
      | fail => exact ih ihs (fun u hu => fit u (by simp [hu]))
      | pass => simp [ihs] at h
      | query j => simp [ihs] at h
    | done b =>
      simp only [e] at h
      split at h
      · exact ih h (fun u hu => fit u (by simp [hu]))
      · rename_i bad
        have r := done_sound hq he s.word s.time { state := ⟨0,hq⟩ } b e
        exact bad (r.symm.trans (fit s (by simp)))

theorem inspect_unknown {q : Nat} (hq : 0<q) {p : Partial q} (ss : List Sample)
    (k : Key q) (h : inspect hq p ss=.query k) : p k=none := by
  induction ss with
  | nil => simp [inspect] at h
  | cons s ss ih =>
    simp only [inspect] at h
    cases e : evaluate hq p s with
    | query j =>
      simp only [e] at h
      cases ihs : inspect hq p ss with
      | fail => simp [ihs] at h
      | pass =>
        simp [ihs] at h
        subst k
        exact query_unknown s.word s.time { state := ⟨0,hq⟩ } _ e
      | query j' =>
        simp [ihs] at h
        subst k
        exact query_unknown s.word s.time { state := ⟨0,hq⟩ } _ e
    | done b =>
      simp only [e] at h
      split at h
      · exact ih h
      · contradiction


def keys (q : Nat) : List (Key q) :=
  (List.finRange q).flatMap fun s => (List.finRange 3).flatMap fun a =>
    (List.finRange 3).map fun d => (s,a,d)

theorem mem_keys {q : Nat} (k : Key q) : k ∈ keys q := by
  obtain ⟨s,a,d⟩ := k
  simp [keys]

theorem keys_length (q : Nat) : (keys q).length=9*q := by
  unfold keys
  rw [Control.length_flat (n:=9) (by intro; rfl),List.length_finRange]
  omega

def unknowns {q : Nat} (p : Partial q) : List (Key q) :=
  (keys q).filter fun k => (p k).isNone

theorem mem_unknowns {q : Nat} (p : Partial q) (k : Key q) :
    k ∈ unknowns p ↔ p k=none := by
  simp [unknowns,mem_keys]

theorem unknowns_fill {q : Nat} (p : Partial q) (k : Key q) (i : Index q) :
    unknowns (fill p k i) = (unknowns p).filter (fun j => decide (j≠k)) := by
  unfold unknowns
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  by_cases e : j=k
  · simp [fill,e]
  · simp [fill,e]

theorem unknowns_decrease {q : Nat} {p : Partial q} {k : Key q}
    (none : p k=none) (i : Index q) :
    (unknowns (fill p k i)).length < (unknowns p).length := by
  rw [unknowns_fill]
  have le := List.length_filter_le (fun j => decide (j≠k)) (unknowns p)
  apply Nat.lt_of_le_of_ne le
  intro eq
  have hk := (List.length_filter_eq_length_iff.mp eq) k ((mem_unknowns p k).mpr none)
  simp at hk

/-- Returns true when a completion fitting all samples has been found.
    The fuel counts newly specified transitions, not machine time.
    A full search uses 9q assignment steps; every leaf is checked using
    the separate actual resource clock of each sample. -/
def search {q : Nat} (hq : 0<q) (ss : List Sample) :
    Nat → Partial q → Bool
  | 0, p =>
    match inspect hq p ss with
    | .pass => true
    | _ => false
  | n+1, p =>
    match inspect hq p ss with
    | .pass => true
    | .fail => false
    | .query k => (List.finRange (actionCount q)).any fun i => search hq ss n (fill p k i)

theorem search_sound {q : Nat} (hq : 0<q) (ss : List Sample) (n : Nat)
    (p : Partial q) (h : search hq ss n p=true) :
    ∃ t : Table q, Extends p t ∧ Fits hq t ss := by
  induction n generalizing p with
  | zero =>
    cases e : inspect hq p ss with
    | pass => exact ⟨complete p,complete_extends p,pass_sound hq (complete_extends p) ss e⟩
    | fail => simp [search,e] at h
    | query k => simp [search,e] at h
  | succ n ih =>
    cases e : inspect hq p ss with
    | pass => exact ⟨complete p,complete_extends p,pass_sound hq (complete_extends p) ss e⟩
    | fail => simp [search,e] at h
    | query k =>
      simp only [search,e,List.any_eq_true] at h
      obtain ⟨i,_,hi⟩ := h
      obtain ⟨t,he,hf⟩ := ih (fill p k i) hi
      exact ⟨t,extends_before_fill (inspect_unknown hq ss k e) he,hf⟩

theorem search_complete {q : Nat} (hq : 0<q) (ss : List Sample) (n : Nat)
    (p : Partial q) (fuel : (unknowns p).length≤n) {t : Table q}
    (he : Extends p t) (fit : Fits hq t ss) : search hq ss n p=true := by
  induction n generalizing p with
  | zero =>
    cases e : inspect hq p ss with
    | pass => simp [search,e]
    | fail => exact False.elim (fail_sound hq he ss e fit)
    | query k =>
      have known := inspect_unknown hq ss k e
      have mem := (mem_unknowns p k).mpr known
      have pos := List.length_pos_of_mem mem
      omega
  | succ n ih =>
    cases e : inspect hq p ss with
    | pass => simp [search,e]
    | fail => exact False.elim (fail_sound hq he ss e fit)
    | query k =>
      have known := inspect_unknown hq ss k e
      have dec := unknowns_decrease known (lookup t k)
      simp only [search,e,List.any_eq_true]
      exact ⟨lookup t k,List.mem_finRange _,ih _ (by omega) (fill_extends he)⟩

def solve {q : Nat} (hq : 0<q) (ss : List Sample) : Bool :=
  search hq ss (9*q) (empty q)

theorem solve_correct {q : Nat} (hq : 0<q) (ss : List Sample) :
    solve hq ss=true ↔ ∃ t : Table q, Fits hq t ss := by
  constructor
  · intro h
    obtain ⟨t,_,fit⟩ := search_sound hq ss _ _ h
    exact ⟨t,fit⟩
  · rintro ⟨t,fit⟩
    have bound := List.length_filter_le (fun k => (empty q k).isNone) (keys q)
    rw [keys_length] at bound
    exact search_complete hq ss _ _ bound (fun k i h => by simp [empty] at h) fit

theorem solve_false_iff {r horizon : Nat} (hr : 0<r) :
    solve hr (CNF.fastSamples r horizon)=false ↔ CNF.CNFTrial r horizon := by
  rw [CNF.fastSamples_eq]
  constructor
  · intro h
    apply (SynthesisSamples.trial_iff_unsat hr).mpr
    intro sat
    obtain ⟨p,fit⟩ := (SynthesisSamples.compile_correct hr _).mp sat
    obtain ⟨t,eq⟩ := program_surjective p
    have fits : Fits hr t (allSamples r horizon) := by
      intro s hs
      rw [eq]; exact fit s hs
    have yes := (solve_correct hr _).mpr ⟨t,fits⟩
    rw [h] at yes
    contradiction
  · intro trial
    cases e : solve hr (allSamples r horizon) with
    | false => rfl
    | true =>
      obtain ⟨t,fit⟩ := (solve_correct hr _).mp e
      exact False.elim ((SynthesisSamples.trial_iff_unsat hr).mp trial
        ((SynthesisSamples.compile_correct hr _).mpr ⟨program t,fit⟩))

end PvsNP.PartialControl
