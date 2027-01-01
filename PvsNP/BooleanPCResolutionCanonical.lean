import PvsNP.BooleanPCClauseSet
import PvsNP.BooleanPCResolutionCompileInvariant
import PvsNP.ResolutionMask

/-! Canonical finite signed-literal rows, with a degree-three proof
of the normalization step itself. -/
set_option autoImplicit false
namespace PvsNP.CNF.BooleanPolynomial.Calculus.Closure
open Degree
open VariableElimination (strip resolve)

/-- Both signs of every original variable, in a fixed order. -/
def literalUniverse (n : Nat) : Clause :=
  (List.range n).flatMap fun i => [⟨i,false⟩,⟨i,true⟩]

theorem literal_universe_length (n : Nat) : (literalUniverse n).length=2*n := by
  unfold literalUniverse
  have h (xs : List Nat) : (xs.flatMap fun i => ([⟨i,false⟩,⟨i,true⟩] : Clause)).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih]; omega
  rw [h,List.length_range]

theorem literal_universe_mem (n : Nat) (l : Literal) : l∈literalUniverse n ↔ l.index<n := by
  rw [literalUniverse,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hl⟩
    simp at hl
    rcases hl with rfl|rfl <;> exact List.mem_range.mp hi
  · intro h
    refine ⟨l.index,List.mem_range.mpr h,?_⟩
    cases l with
    | mk i b => cases b <;> simp

theorem literal_universe_nodup (n : Nat) : (literalUniverse n).Nodup := by
  induction n with
  | zero => simp [literalUniverse]
  | succ n ih =>
    have eq : literalUniverse (n+1)=literalUniverse n++[⟨n,false⟩,⟨n,true⟩] := by
      simp [literalUniverse,List.range_succ]
    rw [eq,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb eq
    have lt := (literal_universe_mem n a).mp ha
    simp at hb
    rcases hb with rfl|rfl <;> subst a <;> simp at lt

def canonicalClause (n : Nat) (c : Clause) : Clause :=
  (literalUniverse n).filter fun l => c.contains l

theorem canonical_mem (n : Nat) (c : Clause) (l : Literal) :
    l∈canonicalClause n c ↔ l.index<n ∧ l∈c := by
  simp [canonicalClause,List.mem_filter,literal_universe_mem]

theorem canonical_length (n : Nat) (c : Clause) : (canonicalClause n c).length≤2*n := by
  rw [←literal_universe_length n]
  exact List.length_filter_le _ _

theorem canonical_length_input (n : Nat) (c : Clause) : (canonicalClause n c).length≤c.length :=
  List.Nodup.length_le_of_subset ((literal_universe_nodup n).filter _)
    (fun l hl => ((canonical_mem n c l).mp hl).2)

theorem canonical_bounded (n : Nat) (c : Clause) :
    ∀ l∈canonicalClause n c,l.index<n :=
  fun l hl => ((canonical_mem n c l).mp hl).1

theorem canonical_exact {n : Nat} {c : Clause} (bd : ∀ l∈c,l.index<n) :
    ∀ l,l∈c ↔ l∈canonicalClause n c := by
  intro l
  rw [canonical_mem]
  exact ⟨fun h => ⟨bd l h,h⟩, And.right⟩

theorem canonical_same {n : Nat} {a b : Clause}
    (same : ∀ l,l∈a ↔ l∈b) : canonicalClause n a=canonicalClause n b := by
  unfold canonicalClause
  apply List.filter_congr
  intro l _
  apply Bool.eq_iff_iff.mpr
  simpa using same l

theorem canonical_idempotent (n : Nat) (c : Clause) :
    canonicalClause n (canonicalClause n c)=canonicalClause n c := by
  change (literalUniverse n).filter (fun l => (canonicalClause n c).contains l)=
    (literalUniverse n).filter (fun l => c.contains l)
  apply List.filter_congr
  intro l hl
  apply Bool.eq_iff_iff.mpr
  simp [canonical_mem,(literal_universe_mem n l).mp hl]

theorem canonical_has {n : Nat} {c : Clause} (bd : ∀ l∈c,l.index<n)
    (i : Nat) (b : Bool) :
    VariableElimination.has i b (canonicalClause n c)=VariableElimination.has i b c := by
  apply Bool.eq_iff_iff.mpr
  rw [VariableElimination.has_exact,VariableElimination.has_exact]
  constructor
  · rintro ⟨l,hl,e,s⟩
    exact ⟨l,(canonical_exact bd l).mpr hl,e,s⟩
  · rintro ⟨l,hl,e,s⟩
    exact ⟨l,(canonical_exact bd l).mp hl,e,s⟩

theorem canonical_valid {n : Nat} {p q : Clause}
    (pb : ∀ l∈p,l.index<n) (qb : ∀ l∈q,l.index<n) (x : Nat) :
    ResolutionProof.valid x (canonicalClause n p) (canonicalClause n q)=ResolutionProof.valid x p q := by
  simp [ResolutionProof.valid,canonical_has pb,canonical_has qb]

theorem canonical_resolve_commutes {n : Nat} {p q : Clause}
    (pb : ∀ l∈p,l.index<n) (qb : ∀ l∈q,l.index<n) (x : Nat) :
    canonicalClause n (resolve x (canonicalClause n p) (canonicalClause n q))=
      canonicalClause n (resolve x p q) := by
  apply canonical_same
  intro l
  simp only [resolve,List.mem_append,strip,List.mem_filter]
  rw [←canonical_exact pb l,←canonical_exact qb l]

def canonicalStep (n : Nat) (f : Formula) (s : ResolutionProof.Step) : Option Formula := do
  let p ← f[s.pos]?
  let q ← f[s.neg]?
  if ResolutionProof.valid s.pivot p q then
    some (f++[canonicalClause n (resolve s.pivot p q)])
  else none

def canonicalRun (n : Nat) : Formula → List ResolutionProof.Step → Option Formula
  | f,[] => some f
  | f,s::ss => (canonicalStep n f s).bind fun g => canonicalRun n g ss

theorem canonical_step_exact {n : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f)
    (s : ResolutionProof.Step) :
    canonicalStep n (f.map (canonicalClause n)) s=
      (ResolutionProof.step f s).map (List.map (canonicalClause n)) := by
  unfold canonicalStep ResolutionProof.step
  simp only [List.getElem?_map]
  cases ep : f[s.pos]? with
  | none => simp
  | some p =>
    cases en : f[s.neg]? with
    | none => simp
    | some q =>
      have pb := bd p (List.mem_of_getElem? ep)
      have qb := bd q (List.mem_of_getElem? en)
      cases hv : ResolutionProof.valid s.pivot p q <;>
        simp [canonical_valid pb qb,hv,canonical_resolve_commutes pb qb]

theorem canonical_run_exact {n : Nat} {f : Formula} (bd : BooleanPolynomial.Bounded n f)
    (ss : List ResolutionProof.Step) :
    canonicalRun n (f.map (canonicalClause n)) ss=
      (ResolutionProof.run f ss).map (List.map (canonicalClause n)) := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    rw [canonicalRun,ResolutionProof.run,canonical_step_exact bd]
    cases h : ResolutionProof.step f s with
    | none => rfl
    | some g =>
      simp only [Option.map_some,Option.bind_some]
      apply ih
      obtain ⟨p,q,ep,eq,_,rfl⟩ := ResolutionProof.step_spec h
      intro c hc
      rcases List.mem_append.mp hc with h|h
      · exact bd c h
      · simp at h
        subst c
        exact bounded_resolve (bd p (List.mem_of_getElem? ep)) (bd q (List.mem_of_getElem? eq))

theorem canonical_empty_iff {n : Nat} {c : Clause} (bd : ∀ l∈c,l.index<n) :
    (canonicalClause n c).isEmpty=c.isEmpty := by
  cases h : canonicalClause n c with
  | nil =>
    cases c with
    | nil => rfl
    | cons l ls =>
      have mem := (canonical_exact bd l).mp (by simp)
      rw [h] at mem
      simp at mem
  | cons l ls =>
    cases c with
    | nil =>
      have mem : l∈canonicalClause n [] := by rw [h]; simp
      simp [canonical_mem] at mem
    | cons k ks => rfl

/-- The original and canonical named outputs are equal in the calculus. -/
theorem canonical_wire_transport {m n a b : Nat} {inputs : List Poly} {c : Clause}
    (nm : n≤m) (bd : ∀ l∈c,l.index<n)
    (ha : clauseWire a c<m) (hb : clauseWire b (canonicalClause n c)<m)
    (left : ClauseDerived m inputs a c)
    (right : ClauseDerived m inputs b (canonicalClause n c)) :
    Derivable m 3 inputs (wireEquality m (clauseWire a c) (clauseWire b (canonicalClause n c))) :=
  clause_set_equal_transport ha hb (fun l hl => Nat.lt_of_lt_of_le (bd l hl) nm)
    left right (canonical_exact bd)

/-- Regular resolution on already canonical parents needs only a raw
temporary row of width at most 4n, and stores a row of width at most 2n. -/
theorem canonical_resolve_lengths {n x : Nat} {p q : Clause}
    (hp : p.length≤2*n) (hq : q.length≤2*n) :
    (resolve x p q).length≤4*n ∧ (canonicalClause n (resolve x p q)).length≤2*n := by
  have a : (strip x p).length≤p.length := List.length_filter_le _ _
  have b : (strip x q).length≤q.length := List.length_filter_le _ _
  exact ⟨by simp [resolve]; omega,canonical_length _ _⟩

/-- One normalized inference adds two pivot gates and four named chains.
Only the canonical output will need to remain visible to later steps. -/
def canonicalStepClauses (n x : Nat) (p q : Clause) : Formula :=
  [strip x p,strip x q,resolve x p q,canonicalClause n (resolve x p q)]

def canonicalStepGates (n fresh x : Nat) (p q : Clause) : List PvsNP.CircuitCNF.Gate :=
  [literalGate ⟨x,true⟩,literalGate ⟨x,false⟩]++
    packedGates (fresh+2) (canonicalStepClauses n x p q)

theorem canonical_step_gate_bound {n fresh x : Nat} {p q : Clause}
    (hp : p.length≤2*n) (hq : q.length≤2*n) :
    (canonicalStepGates n fresh x p q).length≤6+20*n := by
  have a : (strip x p).length≤p.length := List.length_filter_le _ _
  have b : (strip x q).length≤q.length := List.length_filter_le _ _
  obtain ⟨r,c⟩ := canonical_resolve_lengths (x := x) hp hq
  simp only [canonicalStepGates,List.length_append,List.length_cons,List.length_nil,
    packed_gates_length,canonicalStepClauses,literalCount,List.flatten_cons,List.flatten_nil]
  omega

/-- Actual normalized resolution inference: derive the raw intermediate
zero and transport it to the separately allocated canonical row. -/
theorem resolve_canonical_clauses {m n x pStart nStart aStart bStart rStart cStart L K : Nat}
    {p q : Clause} {inputs : List Poly}
    (nm : n≤m) (valid : ResolutionProof.valid x p q=true)
    (hx : x<m) (hL : L<m) (hK : K<m)
    (hp : clauseWire pStart p<m) (hq : clauseWire nStart q<m)
    (ha : clauseWire aStart (strip x p)<m) (hb : clauseWire bStart (strip x q)<m)
    (hr : clauseWire rStart (resolve x p q)<m)
    (hc : clauseWire cStart (canonicalClause n (resolve x p q))<m)
    (pbd : ∀ l∈p,l.index<n) (qbd : ∀ l∈q,l.index<n)
    (pfactor : Derivable m 3 inputs (gateEquation m L (literalGate ⟨x,true⟩)))
    (nfactor : Derivable m 3 inputs (gateEquation m K (literalGate ⟨x,false⟩)))
    (pc : ClauseDerived m inputs pStart p) (qc : ClauseDerived m inputs nStart q)
    (ac : ClauseDerived m inputs aStart (strip x p)) (bc : ClauseDerived m inputs bStart (strip x q))
    (rc : ClauseDerived m inputs rStart (resolve x p q))
    (cc : ClauseDerived m inputs cStart (canonicalClause n (resolve x p q)))
    (pz : Derivable m 3 inputs (bitEquation m (clauseWire pStart p) false))
    (qz : Derivable m 3 inputs (bitEquation m (clauseWire nStart q) false)) :
    Derivable m 3 inputs (bitEquation m (clauseWire cStart (canonicalClause n (resolve x p q))) false) := by
  have raw := resolve_named_clauses valid hx hL hK hp hq ha hb hr
    (fun l hl => Nat.lt_of_lt_of_le (pbd l hl) nm)
    (fun l hl => Nat.lt_of_lt_of_le (qbd l hl) nm) pfactor nfactor pc qc ac bc rc pz qz
  have bd : ∀ l∈resolve x p q,l.index<n := by
    intro l hl
    simp only [resolve,List.mem_append] at hl
    rcases hl with h|h
    · exact strip_bound pbd l h
    · exact strip_bound qbd l h
  exact transport_bit hr hc (by decide) (canonical_wire_transport nm bd hr hc rc cc) raw

end PvsNP.CNF.BooleanPolynomial.Calculus.Closure
