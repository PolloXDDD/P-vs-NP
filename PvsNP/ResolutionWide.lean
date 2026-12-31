import PvsNP.ResolutionDAG
import PvsNP.BooleanRefutationLower

/-! The sharp sparse-refutation obstruction has a short checked
resolution proof and a compact factored DAG for every size. -/
set_option autoImplicit false
namespace PvsNP.CNF.ResolutionProof
open BooleanPolynomial (wideClause)
open BooleanPolynomial.Refutation (negativeUnits wideConflict)
open VariableElimination (has strip resolve)

def chain (next parent : Nat) : Nat → List Step
  | 0 => []
  | k+1 => ⟨k,parent,k+1⟩::chain (next+1) next k

def wideProof (n : Nat) : List Step := chain (n+1) 0 n

theorem chain_length (next parent k : Nat) : (chain next parent k).length=k := by
  induction k generalizing next parent with
  | zero => rfl
  | succ k ih => simp [chain,ih]

theorem wide_clause_succ (k : Nat) :
    wideClause (k+1)=wideClause k++[⟨k,true⟩] := by
  simp [wideClause,List.range_succ]

theorem wide_prefix_absent (k : Nat) (l : Literal) (h : l∈wideClause k) : l.index≠k := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have lt := List.mem_range.mp hi
  change i≠k
  omega

theorem wide_strip (k : Nat) : strip k (wideClause (k+1))=wideClause k := by
  rw [wide_clause_succ,strip,List.filter_append]
  have h : (wideClause k).filter (fun l => l.index != k)=wideClause k :=
    List.filter_eq_self.mpr (fun l hl => by simp [wide_prefix_absent k l hl])
  simp [h]

theorem wide_valid (k : Nat) : valid k (wideClause (k+1)) [⟨k,false⟩]=true := by
  rw [valid_iff,wide_clause_succ]
  refine ⟨?_,?_,by simp [has],by simp [has]⟩
  · exact (VariableElimination.has_exact _ _ _).mpr ⟨⟨k,true⟩,by simp,rfl,rfl⟩
  · apply (VariableElimination.has_false _ _ _).mpr
    rintro ⟨l,hm,idx,sgn⟩
    rcases List.mem_append.mp hm with hm|hm
    · exact wide_prefix_absent k l hm idx
    · simp at hm
      subst l
      contradiction

theorem wide_resolve (k : Nat) :
    resolve k (wideClause (k+1)) [⟨k,false⟩]=wideClause k := by
  rw [resolve,wide_strip]
  simp [strip]

def suffixClauses : Nat → Formula
  | 0 => []
  | k+1 => wideClause k::suffixClauses k

def suffixGates (next parent : Nat) : Nat → List Gate
  | 0 => []
  | k+1 => ⟨parent,k+1,[],wideClause k⟩::suffixGates (next+1) next k

theorem chain_compile (f : Formula) (next parent k : Nat)
    (len : f.length=next) (head : f[parent]?=some (wideClause k))
    (units : ∀ i<k,f[i+1]?=some [⟨i,false⟩]) :
    compile f (chain next parent k)=some (f++suffixClauses k,suffixGates next parent k) := by
  induction k generalizing f next parent with
  | zero => simp [chain,compile,suffixClauses,suffixGates]
  | succ k ih =>
    let s : Step := ⟨k,parent,k+1⟩
    let g := f++[wideClause k]
    have unit := units k (by omega)
    have st : compileStep f s=some (g,⟨parent,k+1,[],wideClause k⟩) := by
      have hs : strip k [⟨k,false⟩]=[] := by simp [strip]
      simp [compileStep,s,head,unit,wide_valid,wide_resolve,gateOf,hs,wide_strip,g]
    have glen : g.length=next+1 := by simp [g,len]
    have newHead : g[next]?=some (wideClause k) := by simp [g,len]
    have newUnits : ∀ i<k,g[i+1]?=some [⟨i,false⟩] := by
      intro i hi
      have orig := units i (by omega)
      have inrange : i+1<f.length := List.getElem?_eq_some_iff.mp orig |>.1
      change (f++[wideClause k])[i+1]?=some [⟨i,false⟩]
      rw [List.getElem?_append_left inrange,orig]
    have sub := ih g (next+1) next glen newHead newUnits
    change compile f (s::chain (next+1) next k)=_
    simp [compile,st,sub,g,suffixClauses,suffixGates,List.append_assoc]

theorem wide_length (n : Nat) : (wideConflict n).length=n+1 := by
  simp [wideConflict,negativeUnits]

theorem wide_units (n i : Nat) (h : i<n) :
    (wideConflict n)[i+1]?=some [⟨i,false⟩] := by
  simp [wideConflict,negativeUnits,h]

theorem wide_compiles (n : Nat) :
    compile (wideConflict n) (wideProof n)=
      some (wideConflict n++suffixClauses n,suffixGates (n+1) 0 n) :=
  chain_compile _ _ _ _ (wide_length n) rfl (wide_units n)

theorem suffix_empty (k : Nat) (hk : 0<k) : []∈suffixClauses k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact List.mem_cons.mpr (.inl rfl)
    | succ k => exact List.mem_cons.mpr (.inr (ih (by omega)))

theorem wide_verified (n : Nat) : verify (wideConflict n) (wideProof n)=true := by
  apply (verify_iff _ _).mpr
  refine ⟨wideConflict n++suffixClauses n,?_,?_⟩
  · rw [←compile_projects,wide_compiles]
    rfl
  · cases n with
    | zero => simp [wideConflict,wideClause]
    | succ n => exact List.mem_append.mpr (.inr (suffix_empty _ (by omega)))

def factorLiterals : List Gate → Nat
  | [] => 0
  | g::gs => g.posFactor.length+g.negFactor.length+factorLiterals gs

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => n+triangular n

theorem factor_count (next parent n : Nat) :
    factorLiterals (suffixGates next parent n)=triangular n := by
  induction n generalizing next parent with
  | zero => rfl
  | succ n ih => simp [suffixGates,factorLiterals,triangular,wideClause,ih]

theorem triangular_exact (n : Nat) : 2*triangular n=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp [triangular,Nat.succ_mul,Nat.mul_succ,Nat.mul_add] at ih ⊢
      omega

/-- Two references and two product gates plus one addition
per resolution step; count the literal factors separately. -/
theorem wide_gap (n : Nat) :
    (wideProof n).length=n ∧ verify (wideConflict n) (wideProof n)=true ∧
    2*factorLiterals (suffixGates (n+1) 0 n)=n*(n-1) ∧
    ∀ hs, BooleanPolynomial.Refutation.check n (wideConflict n) hs=true →
      2^n≤BooleanPolynomial.Refutation.terms hs := by
  exact ⟨chain_length _ _ _,wide_verified n,by rw [factor_count,triangular_exact],
    fun _ => BooleanPolynomial.Refutation.exact_lower⟩

end PvsNP.CNF.ResolutionProof
