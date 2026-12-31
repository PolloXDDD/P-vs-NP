import PvsNP.VariableElimination

/-! A proof is a list of numbered binary resolution steps. Original
clauses occupy the first indices; each valid step appends exactly one
resolvent. Every reference must therefore name an earlier clause.
The checker never performs a satisfiability query. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (holds has strip resolve)

structure Step where
  pivot : Nat
  pos : Nat
  neg : Nat
  deriving DecidableEq, Repr

def valid (x : Nat) (p n : Clause) : Bool :=
  has x true p && !has x false p && has x false n && !has x true n

theorem valid_iff (x : Nat) (p n : Clause) :
    valid x p n=true ↔ has x true p=true ∧ has x false p=false ∧
      has x false n=true ∧ has x true n=false := by
  simp [valid, Bool.and_assoc]

theorem resolve_sound (a : Nat → Bool) (x : Nat) (p n : Clause)
    (h : valid x p n=true) (hp : holds a p) (hn : holds a n) :
    holds a (resolve x p n) := by
  obtain ⟨_,pf,_,nf⟩ := (valid_iff x p n).mp h
  have same : VariableElimination.override a x (a x)=a := by
    funext i
    by_cases e : i=x <;> simp [VariableElimination.override,e]
  apply (VariableElimination.holds_append _ _ _).mpr
  cases e : a x
  · left
    have r := (VariableElimination.holds_override a x (a x) p).mp (same.symm ▸ hp)
    rw [e,pf] at r
    exact r.resolve_right (by decide)
  · right
    have r := (VariableElimination.holds_override a x (a x) n).mp (same.symm ▸ hn)
    rw [e,nf] at r
    exact r.resolve_right (by decide)

def step (f : Formula) (s : Step) : Option Formula := do
  let p ← f[s.pos]?
  let n ← f[s.neg]?
  if valid s.pivot p n then some (f++[resolve s.pivot p n]) else none

def run : Formula → List Step → Option Formula
  | f,[] => some f
  | f,s::ss => (step f s).bind fun g => run g ss

def verify (f : Formula) (ss : List Step) : Bool :=
  match run f ss with
  | none => false
  | some g => g.any List.isEmpty

theorem step_spec {f g : Formula} {s : Step} (h : step f s=some g) :
    ∃ p n, f[s.pos]?=some p ∧ f[s.neg]?=some n ∧
      valid s.pivot p n=true ∧ g=f++[resolve s.pivot p n] := by
  unfold step at h
  cases ep : f[s.pos]? with
  | none => simp [ep] at h
  | some p =>
    cases en : f[s.neg]? with
    | none => simp [ep,en] at h
    | some n =>
      cases ev : valid s.pivot p n with
      | false => simp [ep,en,ev] at h
      | true =>
        refine ⟨p,n,rfl,rfl,ev,?_⟩
        simpa [ep,en,ev] using h.symm

theorem step_subset {f g : Formula} {s : Step} (h : step f s=some g) :
    ∀ c∈f,c∈g := by
  obtain ⟨_,_,_,_,_,rfl⟩ := step_spec h
  exact fun c hc => List.mem_append.mpr (.inl hc)

theorem step_length {f g : Formula} {s : Step} (h : step f s=some g) :
    g.length=f.length+1 := by
  obtain ⟨_,_,_,_,_,rfl⟩ := step_spec h
  simp

theorem step_consequence {f g : Formula} {s : Step} (h : step f s=some g)
    (a : Nat → Bool) (ha : Residual.satisfies a f) : Residual.satisfies a g := by
  obtain ⟨p,n,hp,hn,hv,rfl⟩ := step_spec h
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · exact ha c hc
  · simp at hc
    subst c
    exact resolve_sound a _ p n hv (ha p (List.mem_of_getElem? hp)) (ha n (List.mem_of_getElem? hn))

theorem run_subset {f g : Formula} {ss : List Step} (h : run f ss=some g) :
    ∀ c∈f,c∈g := by
  induction ss generalizing f with
  | nil => simp [run] at h; subst g; exact fun _ hc => hc
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some t =>
      have h' : run t ss=some g := by simpa [run,e] using h
      exact fun c hc => ih h' c (step_subset e c hc)

theorem run_length {f g : Formula} {ss : List Step} (h : run f ss=some g) :
    g.length=f.length+ss.length := by
  induction ss generalizing f with
  | nil => simp [run] at h; simp [←h]
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some t =>
      have h' : run t ss=some g := by simpa [run,e] using h
      rw [ih h',step_length e,List.length_cons]
      omega

theorem run_consequence {f g : Formula} {ss : List Step} (h : run f ss=some g)
    (a : Nat → Bool) (ha : Residual.satisfies a f) : Residual.satisfies a g := by
  induction ss generalizing f with
  | nil => simp [run] at h; subst g; exact ha
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some t =>
      have h' : run t ss=some g := by simpa [run,e] using h
      exact ih h' (step_consequence e a ha)

theorem run_append (f : Formula) (ss ts : List Step) :
    run f (ss++ts)=(run f ss).bind (fun g => run g ts) := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    cases e : step f s <;> simp [run,e,ih]

theorem verify_iff (f : Formula) (ss : List Step) :
    verify f ss=true ↔ ∃ g,run f ss=some g ∧ []∈g := by
  cases e : run f ss with
  | none => simp [verify,e]
  | some g => simp [verify,e,List.any_eq_true,List.isEmpty_iff]

theorem sound {f : Formula} {ss : List Step} (h : verify f ss=true) : ¬ Satisfiable f := by
  obtain ⟨g,runok,empty⟩ := (verify_iff f ss).mp h
  rintro ⟨a,ha⟩
  obtain ⟨l,hl,_⟩ := run_consequence runok a ha [] empty
  contradiction

end PvsNP.CNF.ResolutionProof
