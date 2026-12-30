import PvsNP.InterfaceCNF

/-! Deterministic ordered branching programs with a common finite
state space. Transitions may vary by input position. The residual
bound also applies to any individual layer of a layered diagram:
the state space at the cut must distinguish all inequivalent prefixes. -/
set_option autoImplicit false
namespace PvsNP.CNF.DecisionDiagram

structure Diagram (w : Nat) where
  start : Fin w
  next : Nat → Fin w → Bool → Fin w
  accept : Fin w → Bool

def run {w : Nat} (d : Diagram w) : Nat → Fin w → Bits → Fin w
  | _,s,[] => s
  | i,s,b::bs => run d (i+1) (d.next i s b) bs

def eval {w : Nat} (d : Diagram w) (bs : Bits) : Bool :=
  d.accept (run d 0 d.start bs)

theorem run_append {w : Nat} (d : Diagram w) (i : Nat) (s : Fin w)
    (a b : Bits) :
    run d i s (a++b)=run d (i+a.length) (run d i s a) b := by
  induction a generalizing i s with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,run]
    rw [ih]
    congr 1
    omega

def residualState {w : Nat} (d : Diagram w) (a : Bits) : Fin w :=
  run d 0 d.start a

theorem same_state_same_suffix {w : Nat} (d : Diagram w) {a b : Bits}
    (len : a.length=b.length) (h : residualState d a=residualState d b)
    (s : Bits) : eval d (a++s)=eval d (b++s) := by
  unfold eval
  rw [run_append,run_append,len]
  change d.accept (run d (0+b.length) (residualState d a) s)=
    d.accept (run d (0+b.length) (residualState d b) s)
  rw [h]

/-- A family of prefixes that every pair can distinguish with some
common continuation must land in pairwise distinct layer states. -/
def Separates (f : Bits → Bool) (ps : List Bits) : Prop :=
  ∀ a∈ps, ∀ b∈ps, a≠b → ∃ suffix, f (a++suffix)≠f (b++suffix)

theorem residual_injective_on {w k : Nat} {d : Diagram w}
    {f : Bits → Bool} {ps : List Bits}
    (len : ∀ a∈ps, a.length=k)
    (sep : Separates f ps)
    (correct : ∀ a∈ps, ∀ s, eval d (a++s)=f (a++s))
    {a b : Bits} (ha : a∈ps) (hb : b∈ps)
    (eq : residualState d a=residualState d b) :
    a=b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨s,dist⟩ := sep a ha b hb ne
  apply dist
  rw [← correct a ha s,← correct b hb s]
  exact same_state_same_suffix d ((len a ha).trans (len b hb).symm) eq s

theorem residual_nodup {w k : Nat} {d : Diagram w}
    {f : Bits → Bool} {ps : List Bits}
    (nd : ps.Nodup)
    (len : ∀ a∈ps, a.length=k) (sep : Separates f ps)
    (correct : ∀ a∈ps, ∀ s, eval d (a++s)=f (a++s)) :
    (ps.map (residualState d)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem (R := fun a b : Bits => a≠b) _ nd
  intro a b ha hb ne eq
  exact ne (residual_injective_on len sep correct ha hb eq)

theorem residual_width {w k : Nat} {d : Diagram w}
    {f : Bits → Bool} {ps : List Bits}
    (nd : ps.Nodup)
    (len : ∀ a∈ps, a.length=k) (sep : Separates f ps)
    (correct : ∀ a∈ps, ∀ s, eval d (a++s)=f (a++s)) :
    ps.length≤w := by
  have mapnd := residual_nodup nd len sep correct
  have bound := List.Nodup.length_le_of_subset mapnd
    (l₂ := List.finRange w) (fun s _ => List.mem_finRange s)
  simpa using bound

/-- Fixed-length version: only suffixes of the prescribed length
matter. No correctness claim on malformed longer inputs is needed. -/
def SeparatesAt (f : Bits → Bool) (ps : List Bits) (m : Nat) : Prop :=
  ∀ a∈ps, ∀ b∈ps, a≠b → ∃ s, s.length=m ∧ f (a++s)≠f (b++s)

theorem fixed_width {w k m : Nat} {d : Diagram w}
    {f : Bits → Bool} {ps : List Bits}
    (nd : ps.Nodup)
    (len : ∀ a∈ps, a.length=k) (sep : SeparatesAt f ps m)
    (correct : ∀ a∈ps, ∀ s : Bits, s.length=m → eval d (a++s)=f (a++s)) :
    ps.length≤w := by
  let g := fun bs => if bs.length=k+m then f bs else eval d bs
  have sg : Separates g ps := by
    intro a ha b hb ne
    obtain ⟨s,sl,dist⟩ := sep a ha b hb ne
    exact ⟨s,by simpa [g,len a ha,len b hb,sl] using dist⟩
  apply residual_width (d := d) (f := g) nd len sg
  intro a ha s
  by_cases e : s.length=m
  · simpa [g,len a ha,e] using correct a ha s e
  · simp [g,len a ha,e]

end PvsNP.CNF.DecisionDiagram
