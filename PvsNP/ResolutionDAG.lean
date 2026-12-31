import PvsNP.ResolutionAlgebra
import PvsNP.ResolutionComplete

/-! A checked resolution trace compiles to a shared factored DAG.
Gate i refers to original clauses or earlier gate outputs. Each
gate is a sum of two products of an earlier value by a clause
falsity factor. No coefficient expansion is part of compilation. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open VariableElimination (strip resolve)

structure Gate where
  pos : Nat
  neg : Nat
  posFactor : Clause
  negFactor : Clause
  deriving DecidableEq, Repr

def gateOf (s : Step) (p n : Clause) : Gate :=
  ⟨s.pos,s.neg,strip s.pivot n,strip s.pivot p⟩

def compileStep (f : Formula) (s : Step) : Option (Formula × Gate) := do
  let p ← f[s.pos]?
  let n ← f[s.neg]?
  if valid s.pivot p n then
    some (f++[resolve s.pivot p n],gateOf s p n)
  else none

def compile : Formula → List Step → Option (Formula × List Gate)
  | f,[] => some (f,[])
  | f,s::ss => do
    let (g,z) ← compileStep f s
    let (t,zs) ← compile g ss
    return (t,z::zs)

def evalGate (a : Bits) (vals : List Int) (g : Gate) : Option (List Int) := do
  let p ← vals[g.pos]?
  let n ← vals[g.neg]?
  return vals++[p*falseVal a g.posFactor+n*falseVal a g.negFactor]

def evalGates (a : Bits) : List Int → List Gate → Option (List Int)
  | vals,[] => some vals
  | vals,g::gs => (evalGate a vals g).bind fun ys => evalGates a ys gs

theorem compile_step_run {f t : Formula} {s : Step} (h : step f s=some t) :
    ∃ g,compileStep f s=some (t,g) ∧
      ∀ a,evalGate a (f.map (falseVal a)) g=some (t.map (falseVal a)) := by
  obtain ⟨p,n,hp,hn,hv,rfl⟩ := step_spec h
  refine ⟨gateOf s p n,by simp [compileStep,hp,hn,hv],?_⟩
  intro a
  simp [evalGate,gateOf,List.getElem?_map,hp,hn,List.map_append,resolve_identity a _ _ _ hv]

theorem compile_step_projects (f : Formula) (s : Step) :
    (compileStep f s).map Prod.fst=step f s := by
  unfold compileStep step
  cases ep : f[s.pos]? <;> cases en : f[s.neg]? <;> simp

theorem compile_projects (f : Formula) (ss : List Step) :
    (compile f ss).map Prod.fst=run f ss := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    cases e : compileStep f s with
    | none =>
      have h := compile_step_projects f s
      simp [e] at h
      simp [compile,run,h.symm,e]
    | some r =>
      obtain ⟨t,z⟩ := r
      have h := compile_step_projects f s
      simp [e] at h
      rw [run,h.symm,compile,e]
      have ih' := ih t
      cases ec : compile t ss with
      | none => simp [ec] at ih'; simp [ec,ih'.symm]
      | some r =>
        obtain ⟨u,zs⟩ := r
        simp [ec] at ih'
        simp [ec,ih'.symm]

theorem compile_correct {f t : Formula} {ss : List Step} (h : run f ss=some t) :
    ∃ gs,compile f ss=some (t,gs) ∧ gs.length=ss.length ∧
      ∀ a,evalGates a (f.map (falseVal a)) gs=some (t.map (falseVal a)) := by
  induction ss generalizing f with
  | nil =>
    simp [run] at h
    subst t
    exact ⟨[],rfl,rfl,fun _ => rfl⟩
  | cons s ss ih =>
    cases e : step f s with
    | none => simp [run,e] at h
    | some g =>
      have h' : run g ss=some t := by simpa [run,e] using h
      obtain ⟨z,hz,evalz⟩ := compile_step_run e
      obtain ⟨zs,hzs,len,ev⟩ := ih h'
      exact ⟨z::zs,by simp [compile,hz,hzs],by simp [len],
        fun a => by simp [evalGates,evalz a,ev a]⟩

theorem compiled_correct {f t : Formula} {ss : List Step} {gs : List Gate}
    (h : compile f ss=some (t,gs)) :
    gs.length=ss.length ∧ ∀ a,evalGates a (f.map (falseVal a)) gs=some (t.map (falseVal a)) := by
  have runok : run f ss=some t := by rw [←compile_projects,h]; rfl
  obtain ⟨zs,eq,len,ev⟩ := compile_correct runok
  rw [h] at eq
  have eg : gs=zs := (Prod.mk.inj (Option.some.inj eq)).2
  subst zs
  exact ⟨len,ev⟩

/-- Every accepted proof yields a shared circuit whose designated
output is 1 on the entire Boolean cube, using only the original
false indicators as its linear inputs. -/
theorem proof_dag {f : Formula} {ss : List Step} (h : verify f ss=true) :
    ∃ (t : Formula) (gs : List Gate) (i : Nat),compile f ss=some (t,gs) ∧ gs.length=ss.length ∧
      t[i]?=some [] ∧
      ∀ a, ∃ vs,evalGates a (f.map (falseVal a)) gs=some vs ∧ vs[i]?=some 1 := by
  obtain ⟨t,runok,empty⟩ := (verify_iff f ss).mp h
  obtain ⟨gs,ok,len,ev⟩ := compile_correct runok
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem empty
  have hidx : t[i]?=some [] := by simp [List.getElem?_eq_getElem hi,ei]
  refine ⟨t,gs,i,ok,len,hidx,fun a => ⟨t.map (falseVal a),ev a,?_⟩⟩
  simp [List.getElem?_map,hidx,falseVal,BooleanPolynomial.clauseSat,
    DecisionDiagram.Branching.CoverTable.Signed.indicator]

end PvsNP.CNF.ResolutionProof
