import PvsNP.Residual
import PvsNP.LocalObstruction

/-! Local witnesses glue if they agree on the variables their pieces
actually share. Nothing in this theorem constructs those compatible
witnesses from independently satisfiable pieces. -/
set_option autoImplicit false
namespace PvsNP.CNF.AssignmentGluing
open Residual (satisfies)

def Uses (f : Formula) (i : Nat) : Prop :=
  ∃ c ∈ f, ∃ l ∈ c, l.index=i

def Compatible (fs : List Formula) (u : Formula → Nat → Bool) : Prop :=
  ∀ f ∈ fs, ∀ g ∈ fs, ∀ i, Uses f i → Uses g i → u f i=u g i

def LocalWitnesses (fs : List Formula) (u : Formula → Nat → Bool) : Prop :=
  ∀ f ∈ fs, satisfies (u f) f

noncomputable def glue (fs : List Formula) (u : Formula → Nat → Bool) : Nat → Bool := by
  classical
  exact fun i => if h : ∃ f, f∈fs ∧ Uses f i then u (Classical.choose h) i else false

theorem glue_agrees {fs : List Formula} {u : Formula → Nat → Bool}
    (compat : Compatible fs u) (f : Formula) (hf : f∈fs)
    (i : Nat) (hi : Uses f i) : glue fs u i=u f i := by
  classical
  have h : ∃ g, g∈fs ∧ Uses g i := ⟨f,hf,hi⟩
  have g := Classical.choose_spec h
  unfold glue
  rw [dite_eq_left h]
  exact compat _ g.1 f hf i g.2 hi

theorem glue_satisfies {fs : List Formula} {u : Formula → Nat → Bool}
    (loc : LocalWitnesses fs u) (compat : Compatible fs u) :
    satisfies (glue fs u) fs.flatten := by
  intro c hc
  obtain ⟨f,hf,hm⟩ := List.mem_flatten.mp hc
  obtain ⟨l,hl,yes⟩ := loc f hf c hm
  exact ⟨l,hl,(glue_agrees compat f hf l.index ⟨c,hm,l,hl,rfl⟩).trans yes⟩

theorem satisfiable_iff_compatible (fs : List Formula) :
    Satisfiable fs.flatten ↔ ∃ u, LocalWitnesses fs u ∧ Compatible fs u := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun _ => a,?_,?_⟩
    · intro f hf c hc
      exact ha c (List.mem_flatten.mpr ⟨f,hf,hc⟩)
    · intro f hf g hg i hi hj
      rfl
  · rintro ⟨u,hl,hc⟩
    exact ⟨glue fs u,glue_satisfies hl hc⟩

/-- The uniform cycle counterexample has locally satisfiable pieces
    (for n>0), but no compatible family of local witnesses. -/
theorem cycle_no_glue (n : Nat) :
    ¬ ∃ u, LocalWitnesses ((List.finRange (n+1)).map (LocalObstruction.edge n)) u ∧
      Compatible ((List.finRange (n+1)).map (LocalObstruction.edge n)) u := by
  intro h
  have sat := (satisfiable_iff_compatible _).mpr h
  exact LocalObstruction.full_unsat n sat


def usesB (f : Formula) (i : Nat) : Bool :=
  f.any fun c => c.any fun l : Literal => l.index==i

theorem usesB_correct (f : Formula) (i : Nat) : usesB f i=true ↔ Uses f i := by
  simp [usesB,Uses,List.any_eq_true]

/-- Executable gluing: take the first piece containing the variable.
    No search over Boolean assignments occurs in this step. -/
def glueExec (u : Formula → Nat → Bool) (i : Nat) : List Formula → Bool
  | [] => false
  | f::fs => if usesB f i then u f i else glueExec u i fs

theorem glueExec_agrees {fs : List Formula} {u : Formula → Nat → Bool}
    (compat : Compatible fs u) (f : Formula) (hf : f∈fs)
    (i : Nat) (hi : Uses f i) : glueExec u i fs=u f i := by
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
    cases e : usesB g i with
    | true =>
      simp only [glueExec,e,ite_true]
      exact compat g (by simp) f hf i ((usesB_correct g i).mp e) hi
    | false =>
      simp only [glueExec,e,Bool.false_eq_true,ite_false]
      have tail : f∈gs := by
        rcases List.mem_cons.mp hf with eq | mem
        · subst f
          have yes := (usesB_correct g i).mpr hi
          rw [e] at yes
          contradiction
        · exact mem
      exact ih (fun a ha b hb j hu hv => compat a (by simp [ha]) b (by simp [hb]) j hu hv) tail

theorem glueExec_satisfies {fs : List Formula} {u : Formula → Nat → Bool}
    (loc : LocalWitnesses fs u) (compat : Compatible fs u) :
    satisfies (fun i => glueExec u i fs) fs.flatten := by
  intro c hc
  obtain ⟨f,hf,hm⟩ := List.mem_flatten.mp hc
  obtain ⟨l,hl,yes⟩ := loc f hf c hm
  exact ⟨l,hl,(glueExec_agrees compat f hf l.index ⟨c,hm,l,hl,rfl⟩).trans yes⟩


/-- Disjoint-support pieces are a genuine local-to-global case:
    there are no shared-variable compatibility constraints between
    distinct pieces. -/
def DisjointPieces (fs : List Formula) : Prop :=
  ∀ f ∈ fs, ∀ g ∈ fs, ∀ i, Uses f i → Uses g i → f=g

theorem disjoint_gluing {fs : List Formula} (disj : DisjointPieces fs)
    (loc : ∀ f ∈ fs, Satisfiable f) : Satisfiable fs.flatten := by
  classical
  let u : Formula → Nat → Bool := fun f =>
    if h : f∈fs then Classical.choose (loc f h) else fun _ => false
  have localSat : LocalWitnesses fs u := by
    intro f hf
    unfold u
    rw [dite_eq_left hf]
    exact Classical.choose_spec (loc f hf)
  have compat : Compatible fs u := by
    intro f hf g hg i hi hj
    rw [disj f hf g hg i hi hj]
  exact ⟨fun i => glueExec u i fs,glueExec_satisfies localSat compat⟩

end PvsNP.CNF.AssignmentGluing
